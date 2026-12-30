import MLEJets.NlBetaRep

/-!
# A Matérn `NlBetaFamily` with a smoothness link that is affine near `β₀`

Paper: `supp/part2.tex`, §`sec:nuggetbeta`, `ass:nlbeta`(i) for the Matérn family
`f_{τ,β,α}(ω) = e^τ (α² + |ω|²)^{-β}`, and the proof of `prop:nlbeta`(b).

`maternNlBeta` (`NlBetaMaternFamily`) uses the link `β₋ + s·exp((β−β₀)/s)`, whose second derivative at `β₀` is
`1/s ≠ 0`; then clause (E) of `LocalM` forces `∫M_β²Π ≳ log N_n` (see `NlBetaMaternSymb`). Here the smoothness enters
through a link that is the identity on `[β₀ − h, ∞)` and an exponential tail below, matched `C¹` at `β₀ − h`:

  `b(β) = β` for `β ≥ β₀ − h`,  `b(β) = β₀ − 2h + h·exp((β − β₀ + h)/h)` for `β < β₀ − h`,

with `h = (β₀ − β₋)/2`, so `b > β₋ = β₀ − 2h` everywhere (local domination at every parameter) and
`b = id` near `β₀` (the centred symbol is `exp` of a function linear in `u` on the local set).

* `SmLinkData`: the properties of a smoothness link used to build a Matérn `NlBetaFamily` (general);
* `affLink`, `affLinkD`, `hasDerivAt_affLink`, **`affLinkData`**: the affine-near-`β₀` link;
* **`linkNlBeta`**: the Matérn `NlBetaFamily 2 r d`, `ℓ = θ₀ − b(θ₁)log(a(η)+|ω|²)`, for any link data;
* **`nlbeta_infoConcl_linkFamily`**: `prop:nlbeta`(a) (`NlBetaInfoConcl`) for it (it only sees `ℓ`, `Dℓ` at `ϑ₀`,
  which are those of the raw Matérn coordinates);
* `nlbeta_hypNlBetaInfo_linkFamily_nat`, **`nlbeta_hypNlBetaLocal_linkFamily_nat`**,
  **`nlbeta_hypNlBetaLocal_linkFamily_rep`**: the `HypNlBetaInfo`/`HypNlBetaLocal` wrappers of
  `NlBetaInfoEps`/`NlBetaLocal`/`NlBetaRep` for this family.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Smoothness links -/

/-- **A smoothness link** `b` with derivative `b'`: `b(β₀) = β₀`, `b'(β₀) = 1`, `b > β₋`, `b` increasing, `b' > 0`
increasing. -/
structure SmLinkData (βm β0 : ℝ) where
  b : ℝ → ℝ
  bD : ℝ → ℝ
  deriv : ∀ β, HasDerivAt b (bD β) β
  self : b β0 = β0
  D_self : bD β0 = 1
  lt : ∀ β, βm < b β
  mono : Monotone b
  D_pos : ∀ β, 0 < bD β
  D_mono : Monotone bD

/-- The exponential link of `maternNlBeta` as link data. -/
def expLinkData {βm β0 : ℝ} (h : βm < β0) : SmLinkData βm β0 where
  b := smLink βm β0
  bD := smLinkD βm β0
  deriv := hasDerivAt_smLink h
  self := smLink_self βm β0
  D_self := smLinkD_self βm β0
  lt := lt_smLink h
  mono := fun _ _ hb => smLink_mono h hb
  D_pos := fun _ => Real.exp_pos _
  D_mono := fun _ _ hb => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- **The affine-near-`β₀` link**: `b(β) = β` on `[β₀ − h, ∞)`, `β₀ − 2h + h·exp((β−β₀+h)/h)` below. -/
def affLink (h β0 β : ℝ) : ℝ :=
  if β0 - h ≤ β then β else β0 - 2 * h + h * Real.exp ((β - (β0 - h)) / h)

/-- Its derivative: `1` on `[β₀ − h, ∞)`, `exp((β−β₀+h)/h)` below. -/
def affLinkD (h β0 β : ℝ) : ℝ := if β0 - h ≤ β then 1 else Real.exp ((β - (β0 - h)) / h)

lemma affLink_of_le {h β0 β : ℝ} (hb : β0 - h ≤ β) : affLink h β0 β = β := by simp [affLink, hb]

lemma affLinkD_of_le {h β0 β : ℝ} (hb : β0 - h ≤ β) : affLinkD h β0 β = 1 := by simp [affLinkD, hb]

lemma hasDerivAt_affLink_tail {h : ℝ} (hh : 0 < h) (β0 β : ℝ) :
    HasDerivAt (fun x => β0 - 2 * h + h * Real.exp ((x - (β0 - h)) / h)) (Real.exp ((β - (β0 - h)) / h)) β := by
  have h1 : HasDerivAt (fun x : ℝ => (x - (β0 - h)) / h) (1 / h) β := by
    simpa using ((hasDerivAt_id β).sub_const (β0 - h)).div_const h
  have h2 := (h1.exp.const_mul h).const_add (β0 - 2 * h)
  convert h2 using 1
  field_simp

lemma hasDerivAt_affLink {h : ℝ} (hh : 0 < h) (β0 β : ℝ) : HasDerivAt (affLink h β0) (affLinkD h β0 β) β := by
  rcases lt_trichotomy β (β0 - h) with hlt | heq | hgt
  · have hev : affLink h β0 =ᶠ[𝓝 β] fun x => β0 - 2 * h + h * Real.exp ((x - (β0 - h)) / h) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [affLink, not_le.2 (show x < β0 - h from hx)]
    rw [show affLinkD h β0 β = Real.exp ((β - (β0 - h)) / h) by simp [affLinkD, not_le.2 hlt]]
    exact (hasDerivAt_affLink_tail hh β0 β).congr_of_eventuallyEq hev
  · subst heq
    rw [affLinkD_of_le le_rfl]
    have hR : HasDerivWithinAt (affLink h β0) 1 (Ici (β0 - h)) (β0 - h) :=
      (hasDerivAt_id (β0 - h)).hasDerivWithinAt.congr (fun y hy => affLink_of_le hy) (affLink_of_le le_rfl)
    have hL : HasDerivWithinAt (affLink h β0) 1 (Iic (β0 - h)) (β0 - h) := by
      have ht := (hasDerivAt_affLink_tail hh β0 (β0 - h)).hasDerivWithinAt (s := Iic (β0 - h))
      rw [sub_self, zero_div, Real.exp_zero] at ht
      refine ht.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (show y ≤ β0 - h from hy) with he | hl
        · rw [he, affLink_of_le le_rfl, sub_self, zero_div, Real.exp_zero]; ring
        · simp [affLink, not_le.2 hl]
      · rw [affLink_of_le le_rfl, sub_self, zero_div, Real.exp_zero]; ring
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hev : affLink h β0 =ᶠ[𝓝 β] fun x => x := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact affLink_of_le (le_of_lt hx)
    rw [affLinkD_of_le hgt.le]
    exact (hasDerivAt_id β).congr_of_eventuallyEq hev

/-- **The affine-near-`β₀` link data** with `h = (β₀ − β₋)/2`. -/
def affLinkData {βm β0 : ℝ} (hmβ : βm < β0) : SmLinkData βm β0 where
  b := affLink ((β0 - βm) / 2) β0
  bD := affLinkD ((β0 - βm) / 2) β0
  deriv := hasDerivAt_affLink (by linarith) β0
  self := affLink_of_le (by linarith)
  D_self := affLinkD_of_le (by linarith)
  lt β := by
    unfold affLink
    split_ifs with hb
    · linarith
    · have := Real.exp_pos ((β - (β0 - (β0 - βm) / 2)) / ((β0 - βm) / 2))
      nlinarith
  mono := by
    have hh : 0 < (β0 - βm) / 2 := by linarith
    refine monotone_of_deriv_nonneg ?_ ?_
    · exact fun x => (hasDerivAt_affLink hh β0 x).differentiableAt
    · intro x
      rw [(hasDerivAt_affLink hh β0 x).deriv]
      unfold affLinkD; split_ifs <;> positivity
  D_pos β := by unfold affLinkD; split_ifs <;> positivity
  D_mono := by
    intro x y hxy
    unfold affLinkD
    have hh : 0 < (β0 - βm) / 2 := by linarith
    split_ifs with hx hy hy
    · exact le_rfl
    · exact absurd (hx.trans hxy) hy
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
    · exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hh.le)

/-! ### The Matérn family with a general link -/

section Family

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)

/-- `ℓ(θ,η,ω) = θ₀ − b(θ₁)log(a(η)+|ω|²)`. -/
def linkEll (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) : ℝ :=
  θ 0 - B.b (θ 1) * Real.log (a η + ‖ω‖ ^ 2)

/-- Its `θ`-derivative. -/
def linkDEll (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 -
    Real.log (a η + ‖ω‖ ^ 2) • (B.bD (θ 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

lemma linkDEll_apply (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) (v : Fin 2 → ℝ) :
    linkDEll (d := d) a B θ η ω v = v 0 - B.bD (θ 1) * v 1 * Real.log (a η + ‖ω‖ ^ 2) := by
  simp [linkDEll]; ring

lemma exp_linkEll (ha : ∀ η, 0 < a η) (θ : Fin 2 → ℝ) (η : P2Vec r) (ω : E) :
    Real.exp (linkEll (d := d) a B θ η ω) = Real.exp (θ 0) * (a η + ‖ω‖ ^ 2) ^ (-B.b (θ 1)) := by
  have hp : 0 < a η + ‖ω‖ ^ 2 := by have := ha η; positivity
  rw [linkEll, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hp]
  congr 2; ring

/-- Local domination for `linkEll` at every parameter (`NlBetaFamily.locDom`). -/
lemma linkEll_locDom (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (θ : Fin 2 → ℝ)
    (η : P2Vec r) : ∃ ε > 0, ∃ K s' : ℝ, (d : ℝ) < s' ∧ ∀ t ∈ ball θ ε, ∀ ω : E,
      Real.exp (linkEll a B t η ω) ≤ K * (1 + ‖ω‖) ^ (-s') ∧
        ∀ i, |linkDEll a B t η ω (Pi.single i 1)| ≤ K * (1 + Real.log (1 + ‖ω‖)) := by
    set A := a η
    have hA0 : 0 < A := ha η
    set c := min A 1 / 2
    have hc0 : 0 < c := by have := lt_min hA0 one_pos; positivity
    have hc1 : c ≤ 1 := by have : min A 1 ≤ 1 := min_le_right _ _
                           simp only [c]; linarith
    set Bb := B.b (θ 1 + 1)
    set Cl := |Real.log c| + |Real.log (max A 1)| + 2
    set Dm := B.bD (θ 1 + 1)
    set K := max (Real.exp (θ 0 + 1) * c ^ (-Bb)) (max 1 (Dm * Cl))
    refine ⟨1, one_pos, K, 2 * βm, hdm, fun t ht ω => ?_⟩
    have hdist : ∀ i, |t i - θ i| < 1 := fun i => by
      have := (norm_le_pi_norm (t - θ) i).trans_lt (by rwa [mem_ball, dist_eq_norm] at ht)
      simpa [Real.norm_eq_abs] using this
    have ht0 : t 0 ≤ θ 0 + 1 := by linarith [(abs_lt.1 (hdist 0)).2]
    have ht1 : t 1 ≤ θ 1 + 1 := by linarith [(abs_lt.1 (hdist 1)).2]
    have hb := B.lt (t 1)
    have hbB : B.b (t 1) ≤ Bb := B.mono ht1
    have hβm0 : 0 ≤ βm := by have : (0 : ℝ) ≤ d := by positivity
                             linarith
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg _
    constructor
    · show Real.exp (linkEll a B t η ω) ≤ K * (1 + x) ^ (-(2 * βm))
      rw [exp_linkEll a B ha]
      set b := B.b (t 1)
      obtain ⟨hlo, -⟩ := sq_two_sided hA0 x hx
      have h1 : (A + x ^ 2) ^ (-b) ≤ (c * (1 + x) ^ 2) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
      have h2 : (c * (1 + x) ^ 2) ^ (-b) = c ^ (-b) * (1 + x) ^ (-(2 * b)) := by
        rw [Real.mul_rpow hc0.le (by positivity), show -(2 * b) = 2 * (-b) by ring,
          Real.rpow_mul (by positivity), Real.rpow_two]
      have h3 : c ^ (-b) ≤ c ^ (-Bb) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith)
      have h4 : (1 + x) ^ (-(2 * b)) ≤ (1 + x) ^ (-(2 * βm)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h5 : Real.exp (t 0) ≤ Real.exp (θ 0 + 1) := Real.exp_le_exp.2 ht0
      calc Real.exp (t 0) * (A + x ^ 2) ^ (-b)
          ≤ Real.exp (θ 0 + 1) * (c ^ (-Bb) * (1 + x) ^ (-(2 * βm))) := by
            refine mul_le_mul h5 (h1.trans (h2.le.trans (mul_le_mul h3 h4 (by positivity) (by positivity))))
              (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (θ 0 + 1) * c ^ (-Bb)) * (1 + x) ^ (-(2 * βm)) := by ring
        _ ≤ K * (1 + x) ^ (-(2 * βm)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro i
      show |linkDEll a B t η ω (Pi.single i 1)| ≤ K * (1 + Real.log (1 + x))
      rw [linkDEll_apply]
      have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      have hlog := abs_log_sq_le hA0 x hx
      have hD : B.bD (t 1) ≤ Dm := B.D_mono ht1
      have hD0 : 0 < B.bD (t 1) := B.D_pos _
      have hCl : 0 ≤ Cl := by positivity
      have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have hK2 : Dm * Cl ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      have hprod : B.bD (t 1) * |Real.log (a η + ‖ω‖ ^ 2)| ≤ K * (1 + Real.log (1 + ‖ω‖)) :=
        calc B.bD (t 1) * |Real.log (A + x ^ 2)| ≤ Dm * (Cl * (1 + Real.log (1 + x))) :=
              mul_le_mul hD hlog (abs_nonneg _) (hD0.le.trans hD)
          _ = (Dm * Cl) * (1 + Real.log (1 + x)) := by ring
          _ ≤ K * (1 + Real.log (1 + x)) := mul_le_mul_of_nonneg_right hK2 (by linarith)
      have h1K : (1 : ℝ) ≤ K * (1 + Real.log (1 + ‖ω‖)) := by nlinarith
      fin_cases i
      · simpa [Pi.single_apply] using h1K
      · simpa [Pi.single_apply, abs_mul, abs_of_pos hD0] using hprod

/-- **A Matérn family with the smoothness as a coordinate through a link `b`** (`ass:nlbeta`(i)):
`f = e^{θ₀}(a(η)+|ω|²)^{-b(θ₁)}`, `τ = θ₀`, `β = θ₁`, truth `(τ₀, β₀)`, nuisance `η`. -/
def linkNlBeta (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r) :
    NlBetaFamily 2 r d where
  ℓ := linkEll a B
  Dℓ := linkDEll a B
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
    have h2 := ((B.deriv (θ 1)).comp_hasFDerivAt θ h1).mul_const (Real.log (a η + ‖ω‖ ^ 2))
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := θ)
    exact h0.sub h2
  meas θ η := by
    unfold linkEll
    exact measurable_const.sub (measurable_const.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2))))
  measD θ η b := by
    simp_rw [linkDEll_apply]
    exact measurable_const.mul (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2)))
      |>.const_sub _
  even θ η ω := by simp [linkEll]
  c0 := Real.exp τ0 * max (a η0) 1 ^ (-β0)
  C0 := Real.exp τ0 * (min (a η0) 1 / 2) ^ (-β0)
  c0_pos := by have : (0 : ℝ) < max (a η0) 1 := lt_max_of_lt_right one_pos
               positivity
  lo ω := by
    rw [exp_linkEll a B ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, B.self]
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
    rw [exp_linkEll a B ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, B.self]
    have hβ0 : 0 ≤ β0 := by have : (0 : ℝ) ≤ d := by positivity
                            linarith
    obtain ⟨hlo, -⟩ := sq_two_sided (ha η0) ‖ω‖ (norm_nonneg _)
    have hc : 0 < min (a η0) 1 / 2 := by have := lt_min (ha η0) one_pos; positivity
    have e : (1 + ‖ω‖) ^ (-(2 * β0)) = ((1 + ‖ω‖) ^ 2) ^ (-β0) := by
      rw [show -(2 * β0) = 2 * (-β0) by ring, Real.rpow_mul (by positivity), Real.rpow_two]
    rw [e, mul_assoc, ← Real.mul_rpow hc.le (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith))
      (Real.exp_pos _).le
  score_τ θ η ω := by simp [linkDEll_apply]
  Cβ := |Real.log (min (a η0) 1 / 2)| + |Real.log (max (a η0) 1)|
  score_β ω := by
    rw [linkDEll_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, B.D_self]
    have := abs_log_sq_sub_le (ha η0) ‖ω‖ (norm_nonneg _)
    rw [← abs_neg]
    convert this using 2
    simp [Pi.single_apply]; ring
  locDom θ η := linkEll_locDom a B ha hdm θ η

end Family

section Info

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

lemma linkNlBeta_f0 (ω : E) :
    (linkNlBeta a B ha hdm hmβ τ0 η0).f0 ω = Real.exp τ0 * Part1Lower.maternDens (a η0) β0 ω := by
  simp only [NlBetaFamily.f0, linkNlBeta]
  rw [exp_linkEll a B ha]
  simp [B.self, Part1Lower.maternDens]

/-- `SlowVar f₀` (`ass:tr-density`(ii)) for the family. -/
lemma linkNlBeta_slowVar : GaussianLean.Taper.SlowVar (linkNlBeta a B ha hdm hmβ τ0 η0).f0 := by
  have hν : (d : ℝ) < 2 * β0 := by linarith
  have hs := (Part1Lower.maternBoundaryDensity (d := d) (ha η0) hν).slowVar
  intro R η hη
  obtain ⟨ρ, hρ⟩ := hs R η hη
  refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
  rw [linkNlBeta_f0, linkNlBeta_f0]
  have := mul_le_mul_of_nonneg_left (hρ ω ζ hω hζ) (Real.exp_pos τ0).le
  linarith

lemma linkNlBeta_score_β (ω : E) :
    (linkNlBeta a B ha hdm hmβ τ0 η0).Dℓ (linkNlBeta a B ha hdm hmβ τ0 η0).ϑ0
      (linkNlBeta a B ha hdm hmβ τ0 η0).η0 ω (Pi.single (linkNlBeta a B ha hdm hmβ τ0 η0).iβ 1) =
      -Real.log (a η0 + ‖ω‖ ^ 2) := by
  simp only [linkNlBeta]
  rw [linkDEll_apply]
  simp [B.D_self]

lemma linkNlBeta_jet : ∀ b : Fin 2, b = (linkNlBeta a B ha hdm hmβ τ0 η0).iτ ∨
    b = (linkNlBeta a B ha hdm hmβ τ0 η0).iβ := fun b => by fin_cases b <;> simp [linkNlBeta]

open MLEJets.Bridge GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for the Matérn family with any link** (in particular `affLinkData`): `NlBetaInfoConcl` for
its noisy model in centred coordinates, on designs in a bounded set with nonempty interior, distinct points, fill
distance `≤ C K_n^{-1/d}`, `K_n → ∞`, `L_n = log N_n`. No family hypothesis is left. -/
theorem nlbeta_infoConcl_linkFamily_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    NlBetaInfoConcl
      (fun n => (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0)
      (Fin.castSucc 0) (Fin.castSucc 1) (fun n => noiseFreq β0 (K n)) d :=
  (linkNlBeta a B ha hdm hmβ τ0 η0).nlbeta_infoConcl_matern2_design_K2r L K xd Δ hΔ σ0sq hσ hd hL hD hDi
    hxD hx A hK (linkNlBeta_slowVar a B ha hdm hmβ τ0 η0) hfill
    (fun b => by fin_cases b <;> simp [linkNlBeta]) (ha η0) (linkNlBeta_score_β a B ha hdm hmβ τ0 η0)

open MLEJets.Bridge GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a) for the Matérn family with any link** (in particular `affLinkData`): `NlBetaInfoConcl` for
its noisy model in centred coordinates, on designs in a bounded set with nonempty interior, distinct points, fill
distance `≤ C K_n^{-1/d}`, `K_n → ∞`, `L_n = log N_n`. No family hypothesis is left. -/
theorem nlbeta_infoConcl_linkFamily (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    NlBetaInfoConcl
      (fun n => (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0)
      (Fin.castSucc 0) (Fin.castSucc 1) (fun n => noiseFreq β0 (K n)) d :=
  nlbeta_infoConcl_linkFamily_K2r a B ha hdm hmβ τ0 η0 hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD trivial A hK hfill

open GaussianLean.Taper in
/-- **`HypNlBetaInfo` for the link family with the natural norming** (as `nlbeta_hypNlBetaInfo_maternFamily_nat`). -/
theorem nlbeta_hypNlBetaInfo_linkFamily_nat_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaInfo (Fin.last 2) := by
  have hc := fun Δ hΔ => nlbeta_infoConcl_linkFamily_K2r a B ha hdm hmβ τ0 η0 hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD
    hx A hK hfill
  intro _ _
  exact (linkNlBeta a B ha hdm hmβ τ0 η0).nlbeta_infoEps L K xd
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq)
    σ0sq hσ hd (linkNlBeta_jet a B ha hdm hmβ τ0 η0) hD hxD A hK hcK hKn (hc _ _)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_hnorm L K xd ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hd
      (linkNlBeta_jet a B ha hdm hmβ τ0 η0) hD hxD A hK (hc _ _)) Ds hCm hmenv

open GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`HypNlBetaInfo` for the link family with the natural norming** (as `nlbeta_hypNlBetaInfo_maternFamily_nat`). -/
theorem nlbeta_hypNlBetaInfo_linkFamily_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaInfo (Fin.last 2) :=
  nlbeta_hypNlBetaInfo_linkFamily_nat_K2r a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD trivial A hK hfill hcK hKn Ds hCm hmenv

/-- **The orders of the natural norming for the link family**: `Δₐ² ≍ N_n^{-d}` on the jet and `Δₐ log N_n → 0`
(`natΔ_orders`). -/
theorem linkNlBeta_natΔ_orders_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ j : Fin 2,
      c₁ ≤ (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq β0 (K n) ^ d ∧
      (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq β0 (K n) ^ d ≤ C₁) ∧
    ∀ j : Fin 2, Tendsto (fun n => (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) *
      Real.log (noiseFreq β0 (K n))) atTop (𝓝 0) :=
  (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_orders L K xd (Δ := (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hd (linkNlBeta_jet a B ha hdm hmβ τ0 η0) hD hxD
    A hK (nlbeta_infoConcl_linkFamily_K2r a B ha hdm hmβ τ0 η0 hd L K xd _ _ σ0sq hσ hL hD hDi hxD hx A hK hfill)

set_option linter.unusedVariables false in
/-- **The orders of the natural norming for the link family**: `Δₐ² ≍ N_n^{-d}` on the jet and `Δₐ log N_n → 0`
(`natΔ_orders`). -/
theorem linkNlBeta_natΔ_orders (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ j : Fin 2,
      c₁ ≤ (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq β0 (K n) ^ d ∧
      (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq β0 (K n) ^ d ≤ C₁) ∧
    ∀ j : Fin 2, Tendsto (fun n => (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) *
      Real.log (noiseFreq β0 (K n))) atTop (𝓝 0) :=
  linkNlBeta_natΔ_orders_K2r a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD trivial A hK hfill

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the link family** (as `nlbeta_hypNlBetaLocal_maternFamily_nat`): local atoms read on an
`L²` representation `R` based at `η₀`; inputs `R.LocalM`, (F5) of `R`, the non-local atoms of (c) on `H`. -/
theorem nlbeta_hypNlBetaLocal_linkFamily_nat_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    {X : Type*} [MeasurableSpace X] (R : L2Rep (2 + 1) (P2Vec r) K X) (dl : ℕ) {C₀ : ℝ}
    (hη : R.η₀ = η0) (hLoc : R.LocalM) (h5 : R.HF5 C₀ dl)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel (A.withL2Local R dl)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  intro hb hdes
  obtain ⟨-, c, Cc, hc, hev⟩ := nlbeta_hypNlBetaInfo_linkFamily_nat_K2r a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL
    hD hDi hxD hx (A.withL2Local R dl) hK hfill hcK hKn Ds hCm hmenv hb hdes
  have hnz := (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  exact P2GaussCovData.hypNlBetaLocal_of_l2 (D := ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss) A hη hLoc h5 (fun n => (K n : ℝ)) hc
    (hev.mono fun n hn => hn.2.2) (Cn := 4 * σ0sq ^ 2) (fun e he => by
      have he' : e = Fin.last 2 := (Option.some.inj he).symm
      subst he'
      exact hnz) H hH Ds hb hdes

open GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`HypNlBetaLocal` for the link family** (as `nlbeta_hypNlBetaLocal_maternFamily_nat`): local atoms read on an
`L²` representation `R` based at `η₀`; inputs `R.LocalM`, (F5) of `R`, the non-local atoms of (c) on `H`. -/
theorem nlbeta_hypNlBetaLocal_linkFamily_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    {X : Type*} [MeasurableSpace X] (R : L2Rep (2 + 1) (P2Vec r) K X) (dl : ℕ) {C₀ : ℝ}
    (hη : R.η₀ = η0) (hLoc : R.LocalM) (h5 : R.HF5 C₀ dl)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel (A.withL2Local R dl)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H :=
  nlbeta_hypNlBetaLocal_linkFamily_nat_K2r a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD trivial A hK hfill hcK hKn R dl hη hLoc h5 H hH Ds hCm hmenv

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the link family on the concrete representation** (as
`nlbeta_hypNlBetaLocal_maternFamily_rep`): base point and (F5) discharged; remaining local input `LocalM`. -/
theorem nlbeta_hypNlBetaLocal_linkFamily_rep_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (DrE : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → (E × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin (2 + 1) → (Fin (2 + 1) → ℝ) → P2Vec r → (E × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (2 + 1) → (E × Fin 2) ⊕ ℕ → ℝ)
    (hLoc : ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me).LocalM)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  obtain ⟨C₀, h5⟩ := (linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM_hF5 L K xd
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me hd hD hxD
  exact nlbeta_hypNlBetaLocal_linkFamily_nat_K2r a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A hK
    hfill hcK hKn _ d (C₀ := C₀) rfl hLoc h5 H hH Ds hCm hmenv

open GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`HypNlBetaLocal` for the link family on the concrete representation** (as
`nlbeta_hypNlBetaLocal_maternFamily_rep`): base point and (F5) discharged; remaining local input `LocalM`. -/
theorem nlbeta_hypNlBetaLocal_linkFamily_rep (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (DrE : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → (E × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin (2 + 1) → (Fin (2 + 1) → ℝ) → P2Vec r → (E × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (2 + 1) → (E × Fin 2) ⊕ ℕ → ℝ)
    (hLoc : ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me).LocalM)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H :=
  nlbeta_hypNlBetaLocal_linkFamily_rep_K2r a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD trivial A hK hfill hcK hKn DrE D2rE Me hLoc H hH Ds hCm hmenv

end Info

end MLEJets.NlBeta
