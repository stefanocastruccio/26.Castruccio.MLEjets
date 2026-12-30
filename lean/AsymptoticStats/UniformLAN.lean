import AsymptoticStats.SupBound
import AsymptoticStats.ArgmaxQuadratic
import AsymptoticStats.GaussianScore

/-!
# Uniform LAN on cubes and the expansion of maximizers

Combines the elementary Sobolev bound of `AsymptoticStats.SupBound` (`lem:lk-sup` of the MLE-jets paper, in its
mixed-partial form) with the argmax theorem of `AsymptoticStats.ArgmaxQuadratic`.

**Uniform LAN on cubes.** For random criteria `Gₙ(u)(ω)` (`u : Fin q → ℝ`, sup norm) with quadratic part
`Qₙ(u) = uᵀZₙ - ½uᵀΓₙu` (`quadCrit`), let `Rₙ(u) = Gₙ(u) - Qₙ(u)` be the remainder and `Fₙ S = ∂_S Rₙ` a jointly
measurable family of its mixed partials (`HasMixedPartials`). If `∑_S ∫_{[-T,T]^S} E|∂_S Rₙ(u_S,0)| du_S → 0` for
every `T`, then `UnifQuadApprox P G Z Γ` (balls in the sup norm are contained in cubes). A version uniform in an
auxiliary parameter `η ∈ H₁` (a nuisance) uses a jointly measurable **envelope** `Bₙ S(ω,u) ≥ sup_{η∈H₁}|∂_S Rₙ(u,η)|`.

**Gaussian specialization.** Under `Pₙ = N(0,I)`, if `∂_S Rₙ(u)(z) = ½(zᵀM z - tr M) + c` with `M = Mₙ,S(u)`
symmetric and `c = cₙ,S(u)` deterministic, then `E|∂_S Rₙ(u)| ≤ √(2 tr(M²)) + |c|`
(`lintegral_enorm_quadForm_sub_le`), so `∑_S ∫_{cube}(√(2 tr M²) + |c|) → 0` suffices.

**Expansion of maximizers.** Under `UnifQuadApprox`, eventually symmetric and uniformly coercive `Γₙ`, `Zₙ = O_P(1)`
and a maximizer `ûₙ = O_P(1)` over sets `Uₙ` eventually containing every ball, `ûₙ = Γₙ⁻¹Zₙ + o_P(1)`
(`argmax_quadratic_of_isMaxOn`, with the symmetry/coercivity only required eventually).

## Main results

* `mem_cube_of_norm_le`: `‖u‖ ≤ T ⇒ u ∈ [-T,T]^q`.
* `unifQuadApprox_of_cube`: uniform LAN on cubes ⇒ `UnifQuadApprox`.
* `unifQuadApprox_of_cube_gaussian`: the Gaussian specialization.
* `UnifQuadApproxOn`: `sup_{‖u‖≤T, η∈H₁}|Gₙ(u,η) - Qₙ(u)| = o_P(1)` (existential form, outer probability).
* `unifQuadApproxOn_of_cube_envelope`: uniform LAN on cubes, uniformly in `η ∈ H₁`, via a measurable envelope.
* `UnifQuadApproxOn.comp_sel`: plugging a selection `ηsₙ ∈ H₁` (w.p. `→ 1`) gives `UnifQuadApprox`.
* `UnifQuadApprox.of_close`, `UnifQuadApprox.congr_eventually`: stability under `o_P(1)`-uniform changes and
  changes of finitely many terms.
* `argmax_quadratic_of_isMaxOn_eventually`: the argmax theorem with eventual symmetry and coercivity.
* `mle_expansion_of_cube`: composition, uniform LAN on cubes + coercivity + `Zₙ = O_P(1)` + `ûₙ = O_P(1)` maximizer
  ⇒ `ûₙ = Γₙ⁻¹Zₙ + o_P(1)`.
-/

open MeasureTheory Set Filter Function Matrix
open scoped ENNReal Topology

namespace AsymptoticStats

variable {q : ℕ}

/-- A sup-norm ball is contained in the cube of the same radius: `‖u‖ ≤ T ⇒ u ∈ [-T,T]^q`. -/
lemma mem_cube_of_norm_le {u : Fin q → ℝ} {T : ℝ} (hu : ‖u‖ ≤ T) :
    u ∈ Set.univ.pi fun _ : Fin q => Icc (-T) T := by
  intro i _
  have h := (norm_le_pi_norm u i).trans hu
  rw [Real.norm_eq_abs] at h
  exact ⟨by linarith [neg_abs_le (u i)], (le_abs_self _).trans h⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-! ### Uniform LAN on cubes -/

section Cube

variable {P : ∀ n, Measure (Ω n)}

/-- **Uniform LAN on cubes ⇒ uniform quadratic approximation.** Let `Fₙ S ω` be mixed partials
(`HasMixedPartials`, jointly measurable) of the remainder `Fₙ ∅ ω u = Gₙ(u)(ω) - Qₙ(u)(ω)`,
`Qₙ(u) = uᵀZₙ - ½uᵀΓₙu`. If `∑_S ∫_{[-T,T]^S} E|∂_S Rₙ(u_S,0)| du_S → 0` for every `T`, then
`UnifQuadApprox P G Z Γ`. -/
theorem unifQuadApprox_of_cube [∀ n, SFinite (P n)] {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {F : ∀ n, Finset (Fin q) → Ω n → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n ω u, F n ∅ ω u = G n u ω - quadCrit (Γ n) (Z n ω) u)
    (hF : ∀ n ω, HasMixedPartials fun S => F n S ω) (hmeas : ∀ n S, Measurable (uncurry (F n S)))
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖F n S ω v‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifQuadApprox P G Z Γ := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_cube hF hmeas (hlim T) hε) (fun _ => zero_le) fun n => ?_
  refine measure_mono fun ω ⟨u, hu, hεu⟩ => ⟨u, mem_cube_of_norm_le hu, ?_⟩
  rwa [hrem]

/-- **Gaussian specialization of uniform LAN on cubes.** Under `Pₙ = N(0, I)` on `ℝ^{mₙ}`, suppose every mixed
partial of the remainder is a centred quadratic form plus a deterministic term,
`∂_S Rₙ(u)(z) = ½(zᵀMₙ,S(u)z - tr Mₙ,S(u)) + cₙ,S(u)` with `Mₙ,S(u)` symmetric. If
`∑_S ∫_{[-T,T]^S} (√(2 tr(Mₙ,S²)) + |cₙ,S|)(u_S,0) du_S → 0` for every `T`, then `UnifQuadApprox`. -/
theorem unifQuadApprox_of_cube_gaussian {m : ℕ → ℕ}
    {G : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {F : ∀ n, Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n ω u, F n ∅ ω u = G n u ω - quadCrit (Γ n) (Z n ω) u)
    (hF : ∀ n ω, HasMixedPartials fun S => F n S ω) (hmeas : ∀ n S, Measurable (uncurry (F n S)))
    {M : ∀ n, Finset (Fin q) → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → Finset (Fin q) → (Fin q → ℝ) → ℝ} (hM : ∀ n S v, (M n S v)ᵀ = M n S v)
    (hFeq : ∀ n S z v, F n S z v =
      (1 / 2) * (GaussianLean.quadForm (M n S v) z - (M n S v).trace) + c n S v)
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ENNReal.ofReal (Real.sqrt (2 * (M n S v * M n S v).trace)) + ‖c n S v‖ₑ)
        ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifQuadApprox (fun _ => ProbabilityTheory.multivariateGaussian 0 1) G Z Γ := by
  refine unifQuadApprox_of_cube hrem hF hmeas fun T => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim T) (fun _ => zero_le)
    fun n => Finset.sum_le_sum fun S _ => lmarginal_mono (fun v => ?_) 0
  have hq := lintegral_enorm_quadForm_sub_le 1 (M n S v) Matrix.PosSemidef.one (hM n S v)
  simp only [Matrix.mul_one] at hq
  calc ∫⁻ ω, ‖F n S ω v‖ₑ ∂ProbabilityTheory.multivariateGaussian 0 1
      ≤ ∫⁻ ω, (‖GaussianLean.quadForm (M n S v) ω - (M n S v).trace‖ₑ + ‖c n S v‖ₑ)
          ∂ProbabilityTheory.multivariateGaussian 0 1 := by
        refine lintegral_mono fun ω => ?_
        rw [hFeq n S ω v]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [eNorm_mul]
        refine mul_le_of_le_one_left' ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (by norm_num [abs_of_pos])
    _ = ∫⁻ ω, ‖GaussianLean.quadForm (M n S v) ω - (M n S v).trace‖ₑ
          ∂ProbabilityTheory.multivariateGaussian 0 1 + ‖c n S v‖ₑ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add hq le_rfl

end Cube

/-! ### Uniformity in an auxiliary parameter -/

section Param

variable {N : Type*} {P : ∀ n, Measure (Ω n)}

/-- **Uniform quadratic approximation, uniformly in `η ∈ H₁`**: for every `T` and `ε > 0`,
`Pₙ(∃ u, ‖u‖ ≤ T, ∃ η ∈ H₁, ε ≤ |Gₙ(u,η) - Qₙ(u)|) → 0` (outer probability), `Qₙ(u) = uᵀZₙ - ½uᵀΓₙu`. -/
def UnifQuadApproxOn (P : ∀ n, Measure (Ω n)) (G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ)
    (Z : ∀ n, Ω n → (Fin q → ℝ)) (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) (H₁ : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
    ε ≤ |G n u η ω - quadCrit (Γ n) (Z n ω) u|}) atTop (𝓝 0)

/-- **Uniform LAN on cubes, uniformly in `η ∈ H₁`.** Let `Fₙ S η ω` be mixed partials in `u` (`HasMixedPartials`
for every `n, η, ω`) of the remainder `Fₙ ∅ η ω u = Gₙ(u,η)(ω) - Qₙ(u)(ω)`, and let `Bₙ S` be a jointly measurable
envelope: `|∂_S Rₙ(u,η)(ω)| ≤ Bₙ S (ω,u)` for `η ∈ H₁`. If `∑_S ∫_{[-T,T]^S} E Bₙ S(u_S,0) du_S → 0` for every `T`,
then `UnifQuadApproxOn P G Z Γ H₁`. (No measurability in `η` is needed.) -/
theorem unifQuadApproxOn_of_cube_envelope [∀ n, SFinite (P n)] {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {H₁ : Set N}
    {F : ∀ n, Finset (Fin q) → N → Ω n → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n η ω u, F n ∅ η ω u = G n u η ω - quadCrit (Γ n) (Z n ω) u)
    (hF : ∀ n η ω, HasMixedPartials fun S => F n S η ω)
    {B : ∀ n, Finset (Fin q) → Ω n → (Fin q → ℝ) → ℝ≥0∞} (hBm : ∀ n S, Measurable (uncurry (B n S)))
    (hB : ∀ n S, ∀ η ∈ H₁, ∀ ω v, ‖F n S η ω v‖ₑ ≤ B n S ω v)
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, B n S ω v ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifQuadApproxOn P G Z Γ H₁ := by
  intro T ε hε
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have h0 := ENNReal.Tendsto.div_const (hlim T) (Or.inr hε')
  rw [ENNReal.zero_div] at h0
  -- the measurable random bound
  set K : ∀ n, Ω n → ℝ≥0∞ := fun n ω => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
    (∫⋯∫⁻_S, B n S ω ∂cubeMeasure T) 0 with hK
  have hKm : ∀ n, Measurable (K n) := fun n =>
    Finset.measurable_fun_sum _ fun S _ => measurable_lmarginal_param (hBm n S) T S 0
  have hKint : ∀ n, ∫⁻ ω, K n ω ∂P n = ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, B n S ω v ∂P n) ∂cubeMeasure T) 0 := by
    intro n
    rw [hK, lintegral_finsetSum _ fun S _ => measurable_lmarginal_param (hBm n S) T S 0]
    exact Finset.sum_congr rfl fun S _ => lintegral_lmarginal_swap (P n) (hBm n S) T S 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun n => ?_
  calc P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁, ε ≤ |G n u η ω - quadCrit (Γ n) (Z n ω) u|}
      ≤ P n {ω | ENNReal.ofReal ε ≤ K n ω} := by
        refine measure_mono fun ω ⟨u, hu, η, hη, hεu⟩ => ?_
        change ENNReal.ofReal ε ≤ K n ω
        have h1 := ofReal_abs_le_sum_lmarginal_cube (hF n η ω) (mem_cube_of_norm_le hu)
        rw [hrem] at h1
        refine (ENNReal.ofReal_le_ofReal hεu).trans (h1.trans ?_)
        exact Finset.sum_le_sum fun S _ => lmarginal_mono (fun v => hB n S η hη ω v) 0
    _ ≤ (∫⁻ ω, K n ω ∂P n) / ENNReal.ofReal ε :=
        meas_ge_le_lintegral_div (hKm n).aemeasurable hε' ENNReal.ofReal_ne_top
    _ = _ := by rw [hKint]

/-- **Plugging in a selection.** If `UnifQuadApproxOn P G Z Γ H₁` and `ηsₙ ∈ H₁` with probability `→ 1`, then the
criterion `u ↦ Gₙ(u, ηsₙ)` satisfies `UnifQuadApprox`. -/
theorem UnifQuadApproxOn.comp_sel {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {H₁ : Set N} (hG : UnifQuadApproxOn P G Z Γ H₁)
    {ηs : ∀ n, Ω n → N} (hη : Tendsto (fun n => P n {ω | ηs n ω ∉ H₁}) atTop (𝓝 0)) :
    UnifQuadApprox P (fun n u ω => G n u (ηs n ω) ω) Z Γ := by
  intro T ε hε
  have h := (hG T ε hε).add hη
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro ω ⟨u, hu, hεu⟩
  by_cases hω : ηs n ω ∈ H₁
  · exact Or.inl ⟨u, hu, ηs n ω, hω, hεu⟩
  · exact Or.inr hω

end Param

/-! ### Stability of `UnifQuadApprox` -/

section Stability

variable {P : ∀ n, Measure (Ω n)}

/-- **Uniformly close criteria.** If `UnifQuadApprox P G Z Γ` and `sup_{‖u‖≤T}|G'ₙ(u) - Gₙ(u)| = o_P(1)` for every `T`
(existential form), then `UnifQuadApprox P G' Z Γ`. -/
theorem UnifQuadApprox.of_close {G G' : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hG : UnifQuadApprox P G Z Γ)
    (hclose : ∀ T ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ε ≤ |G' n u ω - G n u ω|}) atTop (𝓝 0)) :
    UnifQuadApprox P G' Z Γ := by
  intro T ε hε
  have h := (hG T (ε / 2) (half_pos hε)).add (hclose T (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro ω ⟨u, hu, hεu⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
  have h1 := hcon.1 u hu
  have h2 := hcon.2 u hu
  have := abs_sub_le (G' n u ω) (G n u ω) (quadCrit (Γ n) (Z n ω) u)
  linarith

/-- `UnifQuadApprox` depends only on the tail of `Γ`: if `Γ'ₙ = Γₙ` eventually, the two are equivalent
(one direction stated). -/
theorem UnifQuadApprox.congr_eventually {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ} (hG : UnifQuadApprox P G Z Γ) (h : ∀ᶠ n in atTop, Γ' n = Γ n) :
    UnifQuadApprox P G Z Γ' := by
  intro T ε hε
  refine (hG T ε hε).congr' ?_
  filter_upwards [h] with n hn
  rw [hn]

end Stability

/-! ### Expansion of maximizers -/

section Argmax

variable {P : ∀ n, Measure (Ω n)}

/-- **Argmax theorem with eventual symmetry and coercivity.** As `argmax_quadratic_of_isMaxOn`, but `Γₙ` need only be
symmetric with `c (x ⬝ᵥ x) ≤ x ⬝ᵥ Γₙ x` for all large `n` (as in the skeleton's `EigBdd`). Proof: replace `Γₙ` by
`I` for the finitely many remaining `n` (with constant `min c 1`). -/
theorem argmax_quadratic_of_isMaxOn_eventually {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {c : ℝ} (hc : 0 < c)
    (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm) (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x)
    (hA : UnifQuadApprox P G Z Γ) (hZ : BddP P (fun n ω => ‖Z n ω‖))
    {U : ℕ → Set (Fin q → ℝ)} (hU : ∀ T : ℝ, ∀ᶠ n in atTop, {u | ‖u‖ ≤ T} ⊆ U n)
    {û : ∀ n, Ω n → (Fin q → ℝ)} (hû : BddP P (fun n ω => ‖û n ω‖))
    (hmax : Tendsto (fun n => P n {ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (û n ω) ω}) atTop (𝓝 0)) :
    ConvP P (fun n ω => ‖û n ω - (Γ n)⁻¹ *ᵥ Z n ω‖) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hsymm.and hcoer)
  classical
  set Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n => if n₀ ≤ n then Γ n else 1 with hΓ'
  have heq : ∀ᶠ n in atTop, Γ' n = Γ n := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [hΓ', hn]
  have hc' : 0 < min c 1 := lt_min hc one_pos
  have hsymm' : ∀ n, (Γ' n).IsSymm := by
    intro n
    by_cases hn : n₀ ≤ n
    · simpa [hΓ', hn] using (hn₀ n hn).1
    · simp [hΓ', hn, Matrix.isSymm_one]
  have hcoer' : ∀ n x, min c 1 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ' n *ᵥ x := by
    intro n x
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    by_cases hn : n₀ ≤ n
    · simp only [hΓ', hn, ite_true]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hxx).trans ((hn₀ n hn).2 x)
    · simp only [hΓ', hn, ite_false, one_mulVec]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hxx).trans (by rw [one_mul])
  have h := argmax_quadratic_of_isMaxOn hc' hsymm' hcoer' (hA.congr_eventually heq) hZ hU hû hmax
  refine h.congr_abs ?_
  filter_upwards [heq] with n hn
  exact ae_of_all _ fun ω => by rw [hn]

/-- **Expansion of maximizers from uniform LAN on cubes** (composition of `unifQuadApprox_of_cube` and
`argmax_quadratic_of_isMaxOn_eventually`). If the remainder `Rₙ = Gₙ - Qₙ` has jointly measurable mixed partials with
`∑_S ∫_{cube} E|∂_S Rₙ| → 0` for every `T`, `Γₙ` is eventually symmetric and uniformly coercive, `Zₙ = O_P(1)`, and
`ûₙ = O_P(1)` maximizes `Gₙ` over `Uₙ` (which eventually contain every ball) with probability `→ 1`, then
`ûₙ = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem mle_expansion_of_cube [∀ n, SFinite (P n)] {G : ∀ n, (Fin q → ℝ) → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {F : ∀ n, Finset (Fin q) → Ω n → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n ω u, F n ∅ ω u = G n u ω - quadCrit (Γ n) (Z n ω) u)
    (hF : ∀ n ω, HasMixedPartials fun S => F n S ω) (hmeas : ∀ n S, Measurable (uncurry (F n S)))
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖F n S ω v‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x) (hZ : BddP P (fun n ω => ‖Z n ω‖))
    {U : ℕ → Set (Fin q → ℝ)} (hU : ∀ T : ℝ, ∀ᶠ n in atTop, {u | ‖u‖ ≤ T} ⊆ U n)
    {û : ∀ n, Ω n → (Fin q → ℝ)} (hû : BddP P (fun n ω => ‖û n ω‖))
    (hmax : Tendsto (fun n => P n {ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (û n ω) ω}) atTop (𝓝 0)) :
    ConvP P (fun n ω => ‖û n ω - (Γ n)⁻¹ *ᵥ Z n ω‖) :=
  argmax_quadratic_of_isMaxOn_eventually hc hsymm hcoer (unifQuadApprox_of_cube hrem hF hmeas hlim) hZ hU hû
    hmax

end Argmax

end AsymptoticStats
