import MLEJets.NlBetaMaternDesign
import MLEJets.MaternConcrete
import MLEJets.LowerTestVec

/-!
# A Matérn `NlBetaFamily` (smoothness as a coordinate, range as a nuisance), and `prop:nlbeta`(a) for it

Paper: `supp/part2.tex`, §`sec:nuggetbeta`, `ass:nlbeta`(i) for the Matérn family
`f_{τ,β,α}(ω) = e^τ (α² + |ω|²)^{-β}` (`β = ν + d/2`, `τ` the log scale, the range `α` a nuisance).

`NlBetaFamily.locDom` asks for local domination at *every* parameter, so the raw parametrisation `β ↦ β` cannot be
used (for `2β ≤ d` the density is not integrable). The smoothness enters through the link
`b(β) = β₋ + (β₀−β₋)exp((β−β₀)/(β₀−β₋))` with `d < 2β₋ < 2β₀`: `b(β₀) = β₀`, `b'(β₀) = 1`, `b > β₋`, `b` increasing.
Near `β₀` it is a smooth local reparametrisation of the smoothness agreeing with the identity to first order, so the
information at the truth (which only sees `∂_βℓ` at `ϑ₀`) is that of the raw Matérn coordinates.

* `smLink`, `smLinkD`: the link and its derivative.
* **`maternNlBeta`**: the `NlBetaFamily 2 r d` with `ℓ(θ,η,ω) = θ₀ − b(θ₁)log(a(η)+|ω|²)` for any positive nuisance
  map `a` (`a(η) = α(η)²`); every field is proved.
* `maternNlBeta_slowVar`: `SlowVar f₀` (from `maternBoundaryDensity`).
* **`nlbeta_infoConcl_maternFamily`**: `prop:nlbeta`(a) (`NlBetaInfoConcl`) for the noisy model of this family on
  designs in a bounded set with nonempty interior, distinct points and fill distance `≤ C K_n^{-1/d}`, `K_n → ∞`,
  `d ≥ 1`, `L_n = log N_n`. This is `nlbeta_infoConcl_matern2_design` with every family hypothesis discharged.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The smoothness link -/

/-- The smoothness link `b(β) = β₋ + (β₀−β₋)exp((β−β₀)/(β₀−β₋))`. -/
def smLink (βm β0 β : ℝ) : ℝ := βm + (β0 - βm) * Real.exp ((β - β0) / (β0 - βm))

/-- Its derivative `b'(β) = exp((β−β₀)/(β₀−β₋))`. -/
def smLinkD (βm β0 β : ℝ) : ℝ := Real.exp ((β - β0) / (β0 - βm))

lemma hasDerivAt_smLink {βm β0 : ℝ} (h : βm < β0) (β : ℝ) :
    HasDerivAt (smLink βm β0) (smLinkD βm β0 β) β := by
  have hne : β0 - βm ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (x - β0) / (β0 - βm)) (1 / (β0 - βm)) β := by
    simpa using ((hasDerivAt_id β).sub_const β0).div_const (β0 - βm)
  have h2 := (h1.exp.const_mul (β0 - βm)).const_add βm
  convert h2 using 1
  · ext x; simp [smLink]
  · simp only [smLinkD]; field_simp

lemma smLink_self (βm β0 : ℝ) : smLink βm β0 β0 = β0 := by simp [smLink]

lemma smLinkD_self (βm β0 : ℝ) : smLinkD βm β0 β0 = 1 := by simp [smLinkD]

lemma lt_smLink {βm β0 : ℝ} (h : βm < β0) (β : ℝ) : βm < smLink βm β0 β := by
  unfold smLink
  have := Real.exp_pos ((β - β0) / (β0 - βm))
  nlinarith

lemma smLink_mono {βm β0 : ℝ} (h : βm < β0) {β β' : ℝ} (hb : β ≤ β') : smLink βm β0 β ≤ smLink βm β0 β' := by
  unfold smLink
  have : Real.exp ((β - β0) / (β0 - βm)) ≤ Real.exp ((β' - β0) / (β0 - βm)) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by linarith))
  nlinarith

/-! ### Elementary bounds on `a + |ω|²` -/

lemma sq_two_sided {a : ℝ} (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) :
    min a 1 / 2 * (1 + x) ^ 2 ≤ a + x ^ 2 ∧ a + x ^ 2 ≤ max a 1 * (1 + x) ^ 2 := by
  have hA : 0 < max a 1 := lt_max_of_lt_right one_pos
  constructor
  · have h1 : min a 1 ≤ a := min_le_left _ _
    have h2 : min a 1 ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg (1 - x), mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · have h1 : a ≤ max a 1 := le_max_left _ _
    have h2 : 1 ≤ max a 1 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x), mul_nonneg hA.le hx]

/-- `|log(a+x²) − 2log(1+x)| ≤ |log(min(a,1)/2)| + |log max(a,1)|`. -/
lemma abs_log_sq_sub_le {a : ℝ} (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) :
    |Real.log (a + x ^ 2) - 2 * Real.log (1 + x)| ≤ |Real.log (min a 1 / 2)| + |Real.log (max a 1)| := by
  obtain ⟨hlo, hup⟩ := sq_two_sided ha x hx
  have hc : 0 < min a 1 / 2 := by have := lt_min ha one_pos; positivity
  have hA : 0 < max a 1 := lt_max_of_lt_right one_pos
  have h1x : 0 < (1 + x) ^ 2 := by positivity
  have e : Real.log ((1 + x) ^ 2) = 2 * Real.log (1 + x) := by
    rw [Real.log_pow]; push_cast; ring
  have l1 := Real.log_le_log (by positivity) hlo
  have l2 := Real.log_le_log (by positivity) hup
  rw [Real.log_mul hc.ne' h1x.ne', e] at l1
  rw [Real.log_mul hA.ne' h1x.ne', e] at l2
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log (min a 1 / 2)), le_abs_self (Real.log (max a 1)),
    abs_nonneg (Real.log (min a 1 / 2)), abs_nonneg (Real.log (max a 1))]

/-- `|log(a+x²)| ≤ C_l(1+log(1+x))`, `C_l = |log(min(a,1)/2)| + |log max(a,1)| + 2`. -/
lemma abs_log_sq_le {a : ℝ} (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) :
    |Real.log (a + x ^ 2)| ≤
      (|Real.log (min a 1 / 2)| + |Real.log (max a 1)| + 2) * (1 + Real.log (1 + x)) := by
  have h := abs_log_sq_sub_le ha x hx
  have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have h3 : |Real.log (a + x ^ 2)| ≤ |Real.log (min a 1 / 2)| + |Real.log (max a 1)| + 2 * Real.log (1 + x) := by
    have := abs_sub_abs_le_abs_sub (Real.log (a + x ^ 2)) (2 * Real.log (1 + x))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.log (1 + x))] at this
    linarith
  have hS : 0 ≤ |Real.log (min a 1 / 2)| + |Real.log (max a 1)| := by positivity
  nlinarith

/-! ### The family -/

section Family

variable {r : ℕ} (a : P2Vec r → ℝ) (βm β0 : ℝ)

/-- `ℓ(θ,η,ω) = θ₀ − b(θ₁)log(a(η)+|ω|²)`. -/
def maternEll (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) : ℝ :=
  θ 0 - smLink βm β0 (θ 1) * Real.log (a η + ‖ω‖ ^ 2)

/-- Its `θ`-derivative. -/
def maternDEll (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 -
    Real.log (a η + ‖ω‖ ^ 2) • (smLinkD βm β0 (θ 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

lemma maternDEll_apply (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) (v : Fin 2 → ℝ) :
    maternDEll (d := d) a βm β0 θ η ω v = v 0 - smLinkD βm β0 (θ 1) * v 1 * Real.log (a η + ‖ω‖ ^ 2) := by
  simp [maternDEll]; ring

lemma exp_maternEll (ha : ∀ η, 0 < a η) (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) :
    Real.exp (maternEll (d := d) a βm β0 θ η ω) =
      Real.exp (θ 0) * (a η + ‖ω‖ ^ 2) ^ (-smLink βm β0 (θ 1)) := by
  have hp : 0 < a η + ‖ω‖ ^ 2 := by have := ha η; positivity
  rw [maternEll, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hp]
  congr 2; ring

/-- Local domination for `maternEll` at every parameter (`NlBetaFamily.locDom`). -/
lemma maternEll_locDom (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (θ : Fin 2 → ℝ)
    (η : P2Vec r) : ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball θ ε, ∀ ω : E,
      Real.exp (maternEll a βm β0 t η ω) ≤ K * (1 + ‖ω‖) ^ (-s') ∧
        ∀ i, |maternDEll a βm β0 t η ω (Pi.single i 1)| ≤ K * (1 + Real.log (1 + ‖ω‖)) := by
    set A := a η
    have hA0 : 0 < A := ha η
    set c := min A 1 / 2
    have hc0 : 0 < c := by have := lt_min hA0 one_pos; positivity
    have hc1 : c ≤ 1 := by have : min A 1 ≤ 1 := min_le_right _ _
                           simp only [c]; linarith
    set B := smLink βm β0 (θ 1 + 1)
    set Cl := |Real.log c| + |Real.log (max A 1)| + 2
    set Dm := smLinkD βm β0 (θ 1 + 1)
    set K := max (Real.exp (θ 0 + 1) * c ^ (-B)) (max 1 (Dm * Cl))
    refine ⟨1, one_pos, K, 2 * βm, hdm, fun t ht ω => ?_⟩
    have hdist : ∀ i, |t i - θ i| < 1 := fun i => by
      have := (norm_le_pi_norm (t - θ) i).trans_lt (by rwa [mem_ball, dist_eq_norm] at ht)
      simpa [Real.norm_eq_abs] using this
    have ht0 : t 0 ≤ θ 0 + 1 := by linarith [(abs_lt.1 (hdist 0)).2]
    have ht1 : t 1 ≤ θ 1 + 1 := by linarith [(abs_lt.1 (hdist 1)).2]
    have hb := lt_smLink hmβ (t 1)
    have hbB : smLink βm β0 (t 1) ≤ B := smLink_mono hmβ ht1
    have hβm0 : 0 ≤ βm := by have : (0 : ℝ) ≤ d := by positivity
                             linarith
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg _
    constructor
    · show Real.exp (maternEll a βm β0 t η ω) ≤ K * (1 + x) ^ (-(2 * βm))
      rw [exp_maternEll a βm β0 ha]
      set b := smLink βm β0 (t 1)
      obtain ⟨hlo, -⟩ := sq_two_sided hA0 x hx
      have h1 : (A + x ^ 2) ^ (-b) ≤ (c * (1 + x) ^ 2) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
      have h2 : (c * (1 + x) ^ 2) ^ (-b) = c ^ (-b) * (1 + x) ^ (-(2 * b)) := by
        rw [Real.mul_rpow hc0.le (by positivity), show -(2 * b) = 2 * (-b) by ring,
          Real.rpow_mul (by positivity), Real.rpow_two]
      have h3 : c ^ (-b) ≤ c ^ (-B) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith)
      have h4 : (1 + x) ^ (-(2 * b)) ≤ (1 + x) ^ (-(2 * βm)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h5 : Real.exp (t 0) ≤ Real.exp (θ 0 + 1) := Real.exp_le_exp.2 ht0
      calc Real.exp (t 0) * (A + x ^ 2) ^ (-b)
          ≤ Real.exp (θ 0 + 1) * (c ^ (-B) * (1 + x) ^ (-(2 * βm))) := by
            refine mul_le_mul h5 (h1.trans (h2.le.trans (mul_le_mul h3 h4 (by positivity) (by positivity))))
              (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (θ 0 + 1) * c ^ (-B)) * (1 + x) ^ (-(2 * βm)) := by ring
        _ ≤ K * (1 + x) ^ (-(2 * βm)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro i
      show |maternDEll a βm β0 t η ω (Pi.single i 1)| ≤ K * (1 + Real.log (1 + x))
      rw [maternDEll_apply]
      have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      have hlog := abs_log_sq_le hA0 x hx
      have hD : smLinkD βm β0 (t 1) ≤ Dm :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by linarith))
      have hD0 : 0 < smLinkD βm β0 (t 1) := Real.exp_pos _
      have hCl : 0 ≤ Cl := by positivity
      have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have hK2 : Dm * Cl ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      have hprod : smLinkD βm β0 (t 1) * |Real.log (a η + ‖ω‖ ^ 2)| ≤ K * (1 + Real.log (1 + ‖ω‖)) :=
        calc smLinkD βm β0 (t 1) * |Real.log (A + x ^ 2)| ≤ Dm * (Cl * (1 + Real.log (1 + x))) :=
              mul_le_mul hD hlog (abs_nonneg _) (Real.exp_pos _).le
          _ = (Dm * Cl) * (1 + Real.log (1 + x)) := by ring
          _ ≤ K * (1 + Real.log (1 + x)) := mul_le_mul_of_nonneg_right hK2 (by linarith)
      have h1K : (1 : ℝ) ≤ K * (1 + Real.log (1 + ‖ω‖)) := by nlinarith
      fin_cases i
      · simpa [Pi.single_apply] using h1K
      · simpa [Pi.single_apply, abs_mul, abs_of_pos hD0] using hprod

/-- **A Matérn family with the smoothness as a coordinate** (`ass:nlbeta`(i)): `f = e^{θ₀}(a(η)+|ω|²)^{-b(θ₁)}`,
`τ = θ₀`, `β = θ₁`, truth `(τ₀, β₀)`, nuisance `η` (e.g. `a(η) = α(η)²`, the range). -/
def maternNlBeta (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r) :
    NlBetaFamily 2 r d where
  ℓ := maternEll a βm β0
  Dℓ := maternDEll a βm β0
  ϑ0 := ![τ0, β0]
  η0 := η0
  iτ := 0
  iβ := 1
  τβ := by decide
  β0 := β0
  β0_eq := by simp
  dim_lt := by linarith
  d1 θ η ω := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := θ)
    have h2 := ((hasDerivAt_smLink hmβ (θ 1)).comp_hasFDerivAt θ h1).mul_const (Real.log (a η + ‖ω‖ ^ 2))
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := θ)
    exact h0.sub h2
  meas θ η := by
    unfold maternEll
    exact measurable_const.sub (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2))))
  measD θ η b := by
    simp_rw [maternDEll_apply]
    exact measurable_const.mul (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2)))
      |>.const_sub _
  even θ η ω := by simp [maternEll]
  c0 := Real.exp τ0 * max (a η0) 1 ^ (-β0)
  C0 := Real.exp τ0 * (min (a η0) 1 / 2) ^ (-β0)
  c0_pos := by have : (0 : ℝ) < max (a η0) 1 := lt_max_of_lt_right one_pos
               positivity
  lo ω := by
    rw [exp_maternEll a βm β0 ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smLink_self]
    have hβ0 : 0 ≤ β0 := by have : (0 : ℝ) ≤ d := by positivity
                            linarith
    obtain ⟨-, hup⟩ := sq_two_sided (ha η0) ‖ω‖ (norm_nonneg _)
    have hA : 0 < max (a η0) 1 := lt_max_of_lt_right one_pos
    have e : (1 + ‖ω‖) ^ (-(2 * β0)) = ((1 + ‖ω‖) ^ 2) ^ (-β0) := by
      rw [show -(2 * β0) = 2 * (-β0) by ring, Real.rpow_mul (by positivity), Real.rpow_two]
    rw [e, mul_assoc, ← Real.mul_rpow hA.le (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by have := ha η0; positivity) hup
      (by linarith)) (Real.exp_pos _).le
  hi ω := by
    rw [exp_maternEll a βm β0 ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smLink_self]
    have hβ0 : 0 ≤ β0 := by have : (0 : ℝ) ≤ d := by positivity
                            linarith
    obtain ⟨hlo, -⟩ := sq_two_sided (ha η0) ‖ω‖ (norm_nonneg _)
    have hc : 0 < min (a η0) 1 / 2 := by have := lt_min (ha η0) one_pos; positivity
    have e : (1 + ‖ω‖) ^ (-(2 * β0)) = ((1 + ‖ω‖) ^ 2) ^ (-β0) := by
      rw [show -(2 * β0) = 2 * (-β0) by ring, Real.rpow_mul (by positivity), Real.rpow_two]
    rw [e, mul_assoc, ← Real.mul_rpow hc.le (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith))
      (Real.exp_pos _).le
  score_τ θ η ω := by simp [maternDEll_apply]
  Cβ := |Real.log (min (a η0) 1 / 2)| + |Real.log (max (a η0) 1)|
  score_β ω := by
    rw [maternDEll_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, smLinkD_self]
    have := abs_log_sq_sub_le (ha η0) ‖ω‖ (norm_nonneg _)
    rw [← abs_neg]
    convert this using 2
    simp [Pi.single_apply]; ring
  locDom θ η := maternEll_locDom a βm β0 ha hdm hmβ θ η

end Family

section Info

variable {r : ℕ} (a : P2Vec r → ℝ) (βm β0 : ℝ) (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0)
  (τ0 : ℝ) (η0 : P2Vec r)

lemma maternNlBeta_f0 (ω : E) :
    (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).f0 ω = Real.exp τ0 * Part1Lower.maternDens (a η0) β0 ω := by
  simp only [NlBetaFamily.f0, maternNlBeta]
  rw [exp_maternEll a βm β0 ha]
  simp [smLink_self, Part1Lower.maternDens]

/-- `SlowVar f₀` (`ass:tr-density`(ii)) for the Matérn family. -/
lemma maternNlBeta_slowVar : GaussianLean.Taper.SlowVar (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).f0 := by
  have hν : (d : ℝ) < 2 * β0 := by linarith
  have hs := (Part1Lower.maternBoundaryDensity (d := d) (ha η0) hν).slowVar
  intro R η hη
  obtain ⟨ρ, hρ⟩ := hs R η hη
  refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
  rw [maternNlBeta_f0, maternNlBeta_f0]
  have := mul_le_mul_of_nonneg_left (hρ ω ζ hω hζ) (Real.exp_pos τ0).le
  linarith

lemma maternNlBeta_score_β (ω : E) :
    (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).Dℓ (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).ϑ0
      (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).η0 ω (Pi.single (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).iβ 1) =
      -Real.log (a η0 + ‖ω‖ ^ 2) := by
  simp only [maternNlBeta]
  rw [maternDEll_apply]
  simp [smLinkD_self]

open MLEJets.Bridge GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for the Matérn family** (smoothness and log scale as the jet, range as a nuisance):
`NlBetaInfoConcl` for its noisy model in centred coordinates, on designs in a bounded set with nonempty interior,
distinct points, fill distance `≤ C K_n^{-1/d}`, `K_n → ∞`, `L_n = log N_n`. No family hypothesis is left. -/
theorem nlbeta_infoConcl_maternFamily_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    NlBetaInfoConcl
      (fun n => (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0)
      (Fin.castSucc 0) (Fin.castSucc 1) (fun n => noiseFreq β0 (K n)) d :=
  (maternNlBeta a βm β0 ha hdm hmβ τ0 η0).nlbeta_infoConcl_matern2_design_K2r L K xd Δ hΔ σ0sq hσ hd hL hD hDi
    hxD hx A hK (maternNlBeta_slowVar a βm β0 ha hdm hmβ τ0 η0) hfill
    (fun b => by fin_cases b <;> simp [maternNlBeta]) (ha η0) (maternNlBeta_score_β a βm β0 ha hdm hmβ τ0 η0)

open MLEJets.Bridge GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a) for the Matérn family** (smoothness and log scale as the jet, range as a nuisance):
`NlBetaInfoConcl` for its noisy model in centred coordinates, on designs in a bounded set with nonempty interior,
distinct points, fill distance `≤ C K_n^{-1/d}`, `K_n → ∞`, `L_n = log N_n`. No family hypothesis is left. -/
theorem nlbeta_infoConcl_maternFamily (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    NlBetaInfoConcl
      (fun n => (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((maternNlBeta a βm β0 ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0)
      (Fin.castSucc 0) (Fin.castSucc 1) (fun n => noiseFreq β0 (K n)) d :=
  nlbeta_infoConcl_maternFamily_K2r a βm β0 ha hdm hmβ τ0 η0 hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD trivial A hK hfill

end Info

end MLEJets.NlBeta
