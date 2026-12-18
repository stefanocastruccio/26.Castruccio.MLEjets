import AsymptoticStats.QuadFormCLT
import AsymptoticStats.ProbLimits

/-!
# Suprema of smooth random fields on a cube (elementary Sobolev bound)

An elementary replacement for the Morrey/Sobolev step bounding `E sup_{|u| ≤ T} |G(u)|` for a random field `G` smooth
in `u ∈ ℝ^q` (MLE-jets paper, `lem:lk-sup` in `source/tool_lik.tex`). Coordinates are indexed by an arbitrary finite
type `ι` (take `ι = Fin q`); the cube is `[-T,T]^ι = Set.univ.pi fun _ => Icc (-T) T`, and iterated integrals over
the coordinates in `S ⊆ ι` are Mathlib's `lmarginal` (`∫⋯∫⁻_S, f ∂μ`) for `μ i = volume.restrict (Icc (-T) T)`
(`cubeMeasure T`), evaluated at `0`: `(∫⋯∫⁻_S, f ∂cubeMeasure T) 0 = ∫_{[-T,T]^S} f(u_S, 0) du_S`. All bounds are in
`ℝ≥0∞` (`‖·‖ₑ`, `ENNReal.ofReal |·|`), so no integrability hypotheses are needed.

**Formulation of the derivatives.** Instead of `iteratedFDeriv`, a family `F : Finset ι → (ι → ℝ) → ℝ` of mixed
partial derivatives is given, with `f = F ∅` and the hypothesis `HasMixedPartials F`: every `F S` is continuous, and
for `i ∉ S` the map `s ↦ F S (update v i s)` has derivative `F (insert i S) (update v i t)` at every `t`, i.e.
`F (insert i S) = ∂ᵢ F S`; hence `F S = ∂_S f` (each coordinate of `S` differentiated once). A function whose mixed
partials `∂_S f` exist and are continuous on all of `ℝ^ι` (e.g. `C^q`) provides such a family; this translation from
`ContDiff` is not formalized here. As stated, continuity and the derivative identities are required on all of `ℝ^ι`
(a field given only near the cube must first be extended), although the proof only uses them on the cube.

## Main results

* `ofReal_abs_le_add_lintegral`: 1-D step, `|g(x)| ≤ |g(0)| + ∫_{-T}^{T} |g'|` for `x ∈ [-T,T]` (FTC).
* `ofReal_abs_le_sum_lmarginal_cube` (deterministic mixed-derivative Sobolev on a cube): for `u ∈ [-T,T]^ι`,
  `|f(u)| ≤ ∑_{S ⊆ ι} ∫_{[-T,T]^S} |∂_S f(u_S, 0)| du_S`; proved by `Finset` induction on the set of coordinates
  already integrated (`ofReal_abs_le_sum_lmarginal_cube_aux`).
* `lintegral_iSup_cube_le` (Tonelli): for a random field with jointly measurable mixed partials,
  `E sup_{cube} |G| ≤ ∑_S ∫_{[-T,T]^S} E|∂_S G(u_S, 0)| du_S` (lower integral of the pointwise supremum, so no
  measurability of the supremum is needed).
* `tendsto_measure_exists_cube` (Markov): if `∑_S ∫ E|∂_S Gₙ| → 0` then `Pₙ(∃ u ∈ cube, ε ≤ |Gₙ(u)|) → 0` for every
  `ε > 0`; `convP_sSup_cube`: `sup_{cube} |Gₙ| = o_P(1)` as `ConvP` (the supremum written as `sSup` of the image);
  `convP_apply_of_cube`: `Gₙ(uₙ) = o_P(1)` for every sequence `uₙ` in the cube.
* `lintegral_enorm_quadForm_sub_le` (Gaussian specialization): for `X ~ N(0,S)` and `M` symmetric,
  `E|XᵀMX - tr(MS)| ≤ √(2 tr(MSMS))` (Cauchy–Schwarz with the variance from `QuadFormCLT`); with `S = 1` this is
  `E|zᵀMz - tr M| ≤ √(2 tr(M²))`. Combine with `lmarginal_mono` to bound the right side of the corollaries when each
  `∂_S Gₙ(u)` is such a centred form.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace AsymptoticStats

/-- **1-D step** (fundamental theorem of calculus): if `g'` is a continuous derivative of `g` on `ℝ` and
`x ∈ [-T,T]`, then `|g(x)| ≤ |g(0)| + ∫_{[-T,T]} |g'|` (in `ℝ≥0∞`). -/
lemma ofReal_abs_le_add_lintegral {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    {T x : ℝ} (hx : x ∈ Icc (-T) T) :
    ENNReal.ofReal |g x| ≤ ENNReal.ofReal |g 0| + ∫⁻ t in Icc (-T) T, ‖g' t‖ₑ := by
  have hftc : ∫ t in (0:ℝ)..x, g' t = g x - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hg'.intervalIntegrable _ _)
  have h1 : ‖∫ t in (0:ℝ)..x, g' t‖ₑ ≤ ∫⁻ t in Icc (-T) T, ‖g' t‖ₑ := by
    rw [← eNorm_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, eNorm_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set ?_)
    intro t ht
    have hT : 0 ≤ T := by linarith [hx.1, hx.2]
    rcases (Set.mem_uIoc.1 ht) with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2, hx.2]⟩
    · exact ⟨by linarith [h.1, hx.1], by linarith [h.2]⟩
  calc ENNReal.ofReal |g x| = ‖g 0 + ∫ t in (0:ℝ)..x, g' t‖ₑ := by
        rw [hftc, add_sub_cancel, Real.eNorm_eq_ofReal_abs]
    _ ≤ ‖g 0‖ₑ + ‖∫ t in (0:ℝ)..x, g' t‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by rw [Real.eNorm_eq_ofReal_abs]; gcongr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `cubeMeasure T i`: Lebesgue measure on `[-T,T]` in every coordinate. -/
noncomputable abbrev cubeMeasure (T : ℝ) : ι → Measure ℝ := fun _ => volume.restrict (Icc (-T) T)

/-- `HasMixedPartials F`: `F S` plays the role of the mixed partial derivative `∂_S (F ∅)` (each coordinate of `S`
differentiated once). Every `F S` is continuous and, for `i ∉ S`, `∂ᵢ (F S) = F (insert i S)` along every line
parallel to the `i`-th axis. -/
def HasMixedPartials (F : Finset ι → (ι → ℝ) → ℝ) : Prop :=
  (∀ S, Continuous (F S)) ∧
    ∀ S i, i ∉ S → ∀ (v : ι → ℝ) (t : ℝ),
      HasDerivAt (fun s => F S (update v i s)) (F (insert i S) (update v i t)) t

omit [Fintype ι] in
/-- Resetting the coordinates of `A` to `0` commutes with updating a coordinate `i ∉ A`. -/
lemma piecewise_insert_update (A : Finset ι) (i : ι) (hi : i ∉ A) (u : ι → ℝ) (t : ℝ) :
    A.piecewise (0 : ι → ℝ) (update u i t) = update ((insert i A).piecewise (0 : ι → ℝ) u) i t := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [Finset.piecewise, hi]
  · by_cases hjA : j ∈ A <;> simp [Finset.piecewise, hj, hjA]

omit [Fintype ι] in
/-- Setting coordinate `i` and then the coordinates of `A` to `0` sets those of `insert i A` to `0`. -/
lemma piecewise_insert_update_zero (A : Finset ι) (i : ι) (u : ι → ℝ) :
    A.piecewise (0 : ι → ℝ) (update u i 0) = (insert i A).piecewise (0 : ι → ℝ) u := by
  ext j
  by_cases hj : j = i
  · subst hj; by_cases hjA : j ∈ A <;> simp [Finset.piecewise, hjA]
  · by_cases hjA : j ∈ A <;> simp [Finset.piecewise, hj, hjA]

/-- Measurability of the sums of iterated integrals appearing in `ofReal_abs_le_sum_lmarginal_cube_aux`. -/
lemma measurable_lmarginal_sum {F : Finset ι → (ι → ℝ) → ℝ} (hF : ∀ S, Continuous (F S)) (T : ℝ)
    (A : Finset ι) (S0 : Finset ι) :
    Measurable (fun x => ∑ B ∈ A.powerset,
      (∫⋯∫⁻_B, (fun v => ‖F (S0 ∪ B) v‖ₑ) ∂cubeMeasure T) x) :=
  Finset.measurable_fun_sum _ fun _ _ => ((hF _).measurable.eNorm).lmarginal _

/-- Induction statement behind `ofReal_abs_le_sum_lmarginal_cube`: for a set `A` of coordinates not yet
differentiated (`Disjoint S0 A`) and `u` with `uᵢ ∈ [-T,T]` for `i ∈ A`,
`|∂_{S0} f(u)| ≤ ∑_{B ⊆ A} ∫_{[-T,T]^B} |∂_{S0 ∪ B} f(u_B, 0_{A∖B}, u_{ι∖A})| du_B`. -/
theorem ofReal_abs_le_sum_lmarginal_cube_aux {F : Finset ι → (ι → ℝ) → ℝ} (hF : HasMixedPartials F)
    {T : ℝ} (A : Finset ι) : ∀ S0 : Finset ι, Disjoint S0 A → ∀ u : ι → ℝ,
      (∀ i ∈ A, u i ∈ Icc (-T) T) →
      ENNReal.ofReal |F S0 u| ≤ ∑ B ∈ A.powerset,
        (∫⋯∫⁻_B, (fun v => ‖F (S0 ∪ B) v‖ₑ) ∂cubeMeasure T) (A.piecewise (0 : ι → ℝ) u) := by
  induction A using Finset.induction_on with
  | empty =>
    intro S0 _ u _
    simp [Real.eNorm_eq_ofReal_abs]
  | @insert i A hi ih =>
    intro S0 hS0 u hu
    have hiS0 : i ∉ S0 := fun h => Finset.disjoint_left.1 hS0 h (Finset.mem_insert_self _ _)
    have hS0A : Disjoint S0 A := hS0.mono_right (Finset.subset_insert _ _)
    have hS0A' : Disjoint (insert i S0) A := Finset.disjoint_insert_left.2 ⟨hi, hS0A⟩
    have huA : ∀ j ∈ A, u j ∈ Icc (-T) T := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    set x := (insert i A).piecewise (0 : ι → ℝ) u with hx
    -- 1-D step in coordinate `i`
    have h1 := ofReal_abs_le_add_lintegral (g := fun s => F S0 (update u i s))
      (g' := fun s => F (insert i S0) (update u i s)) (hF.2 S0 i hiS0 u)
      ((hF.1 _).comp (continuous_const.update i continuous_id)) (hu i (Finset.mem_insert_self _ _))
    simp only [update_eq_self] at h1
    -- first term
    have h2 := ih S0 hS0A (update u i 0) (fun j hj => by
      by_cases hji : j = i
      · exact absurd (hji ▸ hj) hi
      · simpa [hji] using huA j hj)
    rw [piecewise_insert_update_zero] at h2
    -- second term
    have h3 : ∫⁻ t in Icc (-T) T, ‖F (insert i S0) (update u i t)‖ₑ ≤
        ∑ B ∈ A.powerset, (∫⋯∫⁻_insert i B, (fun v => ‖F (S0 ∪ insert i B) v‖ₑ) ∂cubeMeasure T) x := by
      calc ∫⁻ t in Icc (-T) T, ‖F (insert i S0) (update u i t)‖ₑ
          ≤ ∫⁻ t in Icc (-T) T, ∑ B ∈ A.powerset,
              (∫⋯∫⁻_B, (fun v => ‖F (insert i S0 ∪ B) v‖ₑ) ∂cubeMeasure T) (update x i t) := by
            refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
            have := ih (insert i S0) hS0A' (update u i t) (fun j hj => by
              by_cases hji : j = i
              · exact absurd (hji ▸ hj) hi
              · simpa [hji] using huA j hj)
            rw [piecewise_insert_update A i hi] at this
            simpa [Real.eNorm_eq_ofReal_abs] using this
        _ = ∑ B ∈ A.powerset, ∫⁻ t in Icc (-T) T,
              (∫⋯∫⁻_B, (fun v => ‖F (insert i S0 ∪ B) v‖ₑ) ∂cubeMeasure T) (update x i t) := by
            rw [lintegral_finsetSum]
            intro B _
            exact (((hF.1 _).measurable.eNorm).lmarginal _).comp (measurable_update x)
        _ = _ := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hiB : i ∉ B := fun h => hi (Finset.mem_powerset.1 hB h)
            rw [lmarginal_insert _ ((hF.1 _).measurable.eNorm) hiB, Finset.union_insert,
              Finset.insert_union]
    rw [Finset.sum_powerset_insert hi]
    calc ENNReal.ofReal |F S0 u| ≤ _ := h1
      _ ≤ _ := add_le_add h2 h3

/-- **Mixed-derivative Sobolev bound on a cube.** If `F` is a family of mixed partials of `f = F ∅`
(`HasMixedPartials F`) and `u ∈ [-T,T]^ι`, then `|f(u)| ≤ ∑_{S ⊆ ι} ∫_{[-T,T]^S} |∂_S f(u_S, 0)| du_S`, the inner
integral being `(∫⋯∫⁻_S, ‖F S‖ₑ ∂cubeMeasure T) 0`. -/
theorem ofReal_abs_le_sum_lmarginal_cube {F : Finset ι → (ι → ℝ) → ℝ} (hF : HasMixedPartials F)
    {T : ℝ} {u : ι → ℝ} (hu : u ∈ Set.univ.pi fun _ => Icc (-T) T) :
    ENNReal.ofReal |F ∅ u| ≤ ∑ S ∈ (Finset.univ : Finset ι).powerset,
        (∫⋯∫⁻_S, (fun v => ‖F S v‖ₑ) ∂cubeMeasure T) 0 := by
  have := ofReal_abs_le_sum_lmarginal_cube_aux hF Finset.univ ∅ (Finset.disjoint_empty_left _) u
    (fun i _ => hu i (Set.mem_univ i))
  simpa using this

section Random

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] in
/-- A parameter-dependent iterated integral `ω ↦ (∫⋯∫⁻_S, h ω) x` is measurable when `h` is jointly
measurable. -/
lemma measurable_lmarginal_param {h : Ω → (ι → ℝ) → ℝ≥0∞} (hh : Measurable (uncurry h)) (T : ℝ)
    (S : Finset ι) (x : ι → ℝ) :
    Measurable (fun ω => (∫⋯∫⁻_S, h ω ∂cubeMeasure T) x) := by
  unfold lmarginal
  refine Measurable.lintegral_prod_right' (f := fun p : Ω × (∀ i : S, ℝ) => h p.1 (updateFinset x S p.2)) ?_
  exact hh.comp (measurable_fst.prodMk (measurable_updateFinset.comp measurable_snd))

omit [Fintype ι] in
/-- Tonelli: the expectation commutes with the iterated integral `∫⋯∫⁻_S` for a jointly measurable integrand. -/
lemma lintegral_lmarginal_swap (P : Measure Ω) [SFinite P] {h : Ω → (ι → ℝ) → ℝ≥0∞}
    (hh : Measurable (uncurry h)) (T : ℝ) (S : Finset ι) (x : ι → ℝ) :
    ∫⁻ ω, (∫⋯∫⁻_S, h ω ∂cubeMeasure T) x ∂P =
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, h ω v ∂P) ∂cubeMeasure T) x := by
  unfold lmarginal
  refine lintegral_lintegral_swap (f := fun ω (y : ∀ i : S, ℝ) => h ω (updateFinset x S y)) ?_
  exact (hh.comp (measurable_fst.prodMk (measurable_updateFinset.comp measurable_snd))).aemeasurable

/-- The deterministic bound `∑_{S ⊆ ι} ∫_{[-T,T]^S} |D S (u_S, 0)| du_S` of `ofReal_abs_le_sum_lmarginal_cube`. -/
noncomputable def cubeBound (D : Finset ι → (ι → ℝ) → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ∑ S ∈ (Finset.univ : Finset ι).powerset, (∫⋯∫⁻_S, (fun v => ‖D S v‖ₑ) ∂cubeMeasure T) 0

/-- The random bound `ω ↦ cubeBound (D · ω) T` is measurable when every `D S` is jointly measurable. -/
lemma measurable_cubeBound {D : Finset ι → Ω → (ι → ℝ) → ℝ} (hD : ∀ S, Measurable (uncurry (D S)))
    (T : ℝ) : Measurable (fun ω => cubeBound (fun S => D S ω) T) :=
  Finset.measurable_fun_sum _ fun S _ =>
    measurable_lmarginal_param (h := fun ω v => ‖D S ω v‖ₑ) (hD S).eNorm T S 0

/-- Expectation of the random bound: `E cubeBound = ∑_S ∫_{[-T,T]^S} E|D S (u_S, 0)| du_S` (Tonelli). -/
lemma lintegral_cubeBound (P : Measure Ω) [SFinite P] {D : Finset ι → Ω → (ι → ℝ) → ℝ}
    (hD : ∀ S, Measurable (uncurry (D S))) (T : ℝ) :
    ∫⁻ ω, cubeBound (fun S => D S ω) T ∂P = ∑ S ∈ (Finset.univ : Finset ι).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖D S ω v‖ₑ ∂P) ∂cubeMeasure T) 0 := by
  unfold cubeBound
  rw [lintegral_finsetSum _ fun S _ =>
    measurable_lmarginal_param (h := fun ω v => ‖D S ω v‖ₑ) (hD S).eNorm T S 0]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact lintegral_lmarginal_swap P (h := fun ω v => ‖D S ω v‖ₑ) (hD S).eNorm T S 0

/-- **Expected supremum on the cube.** For a random field `G = D ∅` whose mixed partials `D S`
(`HasMixedPartials` for every `ω`) are jointly measurable,
`E sup_{u ∈ [-T,T]^ι} |G(u)| ≤ ∑_S ∫_{[-T,T]^S} E|∂_S G(u_S, 0)| du_S`; the left side is the lower integral of the
pointwise supremum, which need not be measurable. -/
theorem lintegral_iSup_cube_le {P : Measure Ω} [SFinite P] {D : Finset ι → Ω → (ι → ℝ) → ℝ}
    (hF : ∀ ω, HasMixedPartials fun S => D S ω) (hD : ∀ S, Measurable (uncurry (D S))) (T : ℝ) :
    ∫⁻ ω, (⨆ u ∈ Set.univ.pi fun _ : ι => Icc (-T) T, ENNReal.ofReal |D ∅ ω u|) ∂P ≤
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖D S ω v‖ₑ ∂P) ∂cubeMeasure T) 0 := by
  rw [← lintegral_cubeBound P hD T]
  exact lintegral_mono fun ω => iSup₂_le fun u hu => ofReal_abs_le_sum_lmarginal_cube (hF ω) hu

end Random

section Seq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **`o_P(1)` for suprema, event form.** If `∑_S ∫_{[-T,T]^S} E|∂_S Gₙ(u_S, 0)| du_S → 0`, then for every
`ε > 0`, `Pₙ(∃ u ∈ [-T,T]^ι, ε ≤ |Gₙ(u)|) → 0` (outer measure; Markov's inequality for the measurable bound). -/
theorem tendsto_measure_exists_cube {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {D : ∀ n, Finset ι → Ω n → (ι → ℝ) → ℝ} (hF : ∀ n ω, HasMixedPartials fun S => D n S ω)
    (hD : ∀ n S, Measurable (uncurry (D n S))) {T : ℝ}
    (hlim : Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset ι).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖D n S ω v‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ∃ u ∈ Set.univ.pi fun _ : ι => Icc (-T) T, ε ≤ |D n ∅ ω u|})
      atTop (𝓝 0) := by
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have h0 := ENNReal.Tendsto.div_const hlim (Or.inr hε')
  rw [ENNReal.zero_div] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun n => ?_
  calc P n {ω | ∃ u ∈ Set.univ.pi fun _ : ι => Icc (-T) T, ε ≤ |D n ∅ ω u|}
      ≤ P n {ω | ENNReal.ofReal ε ≤ cubeBound (fun S => D n S ω) T} := by
        refine measure_mono fun ω ⟨u, hu, hεu⟩ => ?_
        exact (ENNReal.ofReal_le_ofReal hεu).trans (ofReal_abs_le_sum_lmarginal_cube (hF n ω) hu)
    _ ≤ (∫⁻ ω, cubeBound (fun S => D n S ω) T ∂P n) / ENNReal.ofReal ε :=
        meas_ge_le_lintegral_div (measurable_cubeBound (hD n) T).aemeasurable hε'
          ENNReal.ofReal_ne_top
    _ = _ := by rw [lintegral_cubeBound (P n) (hD n) T]

/-- Under the hypothesis of `tendsto_measure_exists_cube`, `Gₙ(uₙ) = o_P(1)` for every sequence `uₙ` in the
cube. -/
theorem convP_apply_of_cube {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {D : ∀ n, Finset ι → Ω n → (ι → ℝ) → ℝ} (hF : ∀ n ω, HasMixedPartials fun S => D n S ω)
    (hD : ∀ n S, Measurable (uncurry (D n S))) {T : ℝ}
    (hlim : Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset ι).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖D n S ω v‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0))
    {u : ℕ → ι → ℝ} (hu : ∀ n, u n ∈ Set.univ.pi fun _ : ι => Icc (-T) T) :
    ConvP P (fun n ω => D n ∅ ω (u n)) := fun _ hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_cube hF hD hlim hε) (fun _ => zero_le)
    fun n => measure_mono fun _ hω => ⟨u n, hu n, hω⟩

/-- **`sup_{cube} |Gₙ| = o_P(1)`** under the hypothesis of `tendsto_measure_exists_cube`; the supremum is the real
`sSup` of `|Gₙ|` over the cube (finite: `Gₙ` is continuous and the cube compact; `0` if the cube is empty). -/
theorem convP_sSup_cube {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {D : ∀ n, Finset ι → Ω n → (ι → ℝ) → ℝ} (hF : ∀ n ω, HasMixedPartials fun S => D n S ω)
    (hD : ∀ n S, Measurable (uncurry (D n S))) {T : ℝ}
    (hlim : Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset ι).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, ‖D n S ω v‖ₑ ∂P n) ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    ConvP P (fun n ω => sSup ((fun u => |D n ∅ ω u|) '' Set.univ.pi fun _ : ι => Icc (-T) T)) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_cube hF hD hlim (half_pos hε)) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set s := (fun u => |D n ∅ ω u|) '' Set.univ.pi fun _ : ι => Icc (-T) T
  have hs0 : 0 ≤ sSup s := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hω
    simp only [abs_zero] at hω; linarith
  have hbdd : BddAbove s := (isCompact_univ_pi fun _ => isCompact_Icc).bddAbove_image
    (((hF n ω).1 ∅).abs.continuousOn)
  rw [abs_of_nonneg hs0] at hω
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show ε / 2 < sSup s by linarith)
  exact ⟨u, hu, hlt.le⟩

end Seq

section Gaussian

open Matrix GaussianLean ProbabilityTheory

variable {m : ℕ}

/-- **First absolute moment of a centred Gaussian quadratic form**: for `X ~ N(0,S)` and `M` symmetric,
`E|XᵀMX - tr(MS)| ≤ √(2 tr(MSMS))` (Cauchy–Schwarz `(E|Y|)² ≤ E Y²`, with `E Y² = 2 tr(MSMS)` from
`integral_quadForm_mul`). For `S = 1`: `E|zᵀMz - tr M| ≤ √(2 tr(M²))`. -/
theorem lintegral_enorm_quadForm_sub_le (S M : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef)
    (hM : Mᵀ = M) :
    ∫⁻ x, ‖quadForm M x - (M * S).trace‖ₑ ∂multivariateGaussian 0 S ≤
      ENNReal.ofReal (Real.sqrt (2 * (M * S * M * S).trace)) := by
  set X : EuclideanSpace ℝ (Fin m) → ℝ := fun x => quadForm M x - (M * S).trace with hXdef
  have hX : MemLp X 2 (multivariateGaussian 0 S) := (memLp_quadForm S M hS hM).sub (memLp_const _)
  have hXa : MemLp (fun x => |X x|) 2 (multivariateGaussian 0 S) := hX.abs
  have hint : Integrable X (multivariateGaussian 0 S) := hX.integrable one_le_two
  have h2 : ∫ x, X x ^ 2 ∂multivariateGaussian 0 S = 2 * (M * S * M * S).trace := by
    simpa [hXdef, pow_two] using integral_quadForm_mul S M M hS hM hM
  have hv := variance_nonneg (fun x => |X x|) (multivariateGaussian 0 S)
  rw [variance_eq_sub hXa] at hv
  simp only [Pi.pow_apply, sq_abs] at hv
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  refine ENNReal.ofReal_le_ofReal ((Real.le_sqrt (integral_nonneg fun _ => norm_nonneg _)
    (by rw [← h2]; exact integral_nonneg fun _ => sq_nonneg _)).2 ?_)
  simp only [Real.norm_eq_abs]
  rw [← h2]; linarith

end Gaussian

end AsymptoticStats
