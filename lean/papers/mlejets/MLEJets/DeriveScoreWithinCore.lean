import MLEJets.GaussianMorreyB
import AsymptoticStats.MorreyWithin

/-!
# The score remainder of (b) with derivatives within cubes, eventually in `n` (Morrey route)

`LK.Exper.ScoreCubeGaussianD1` (`MLEJets.GaussianMorreyB`) asks for **global** first partials of the score remainder
fields `u ↦ Mqₙ,ₐ(u)`, `u ↦ cₙ,ₐ(u)` on all of `ℝ^q` and for **every** `n`. The paper's hypotheses ((E) on
`𝒰ₙ × H`, the local hypotheses at the base point, all "for large `n`") only give regularity on bounded sets and
eventually in `n`; since the remainder identity pins `Mqₙ,ₐ(u)` down (it is the symmetric matrix of a quadratic form in
`x`), the global form is **not** derivable from them. This file gives the local form, as in `LkSupMatCondWithin` for
(d3): derivatives within the cube `[-T,T]^q` (`AsymptoticStats.MatC1On`), the remainder identity on the cube, both for
every `T` and eventually in `n`, and the consumer through `AsymptoticStats.tendsto_measure_exists_whitenedQuad_within`.

## Main results

* `LK.unifScoreApprox_of_cube_within`: the generic consumer (whitened data `x ~ N(0,I)`).
* `LK.Exper.ScoreCubeWithin`, `LK.Exper.ScoreCubeWithin.unifScoreApprox`: the local condition ⇒ `UnifScoreApprox`
  (the conclusion of `LK.Exper.ScoreCubeGaussianD1.unifScoreApprox`).
* `P2Model.ScoreCubeWithin`, `P3Model.ScoreCubeWithin` with `.unifScoreApprox`, and
  `p2LkMain_b_onestep_of_gaussian_within`, `p3LkMain_b_onestep_of_gaussian_within` (local versions of the
  `…_D1` forms of `MLEJets.GaussianMorreyB`).
* `LK.Exper.ScoreCubeGaussianD1.toWithin`: the old (global) form implies the local one (so the new input is weaker).
* `tendsto_setLIntegral_chaosMom_of_unif`: uniform smallness `sup_K tr M² ≤ δₙ`, `sup_K |c| ≤ δₙ`, `δₙ → 0` on a set
  of finite measure ⇒ `∫_K chaosMom s M c → 0` (reduction of the moment conditions to uniform Hilbert–Schmidt
  bounds).
* `LK.Exper.ScoreUnifHS`, `LK.Exper.ScoreUnifHS.toWithin`: the **uniform Hilbert–Schmidt form** of the score
  condition (the matrix-level statement of the paper's proof of (b): `sup_{cube}‖Mq‖_HS`, `|c|`, `‖∂ₖMq‖_HS`, `|∂ₖc|`
  tend to `0`) ⇒ `ScoreCubeWithin` with `s = q + 2`.

The `Exper`-level consumers of the field `b` (`MLEJets.Bridge.lkB_of_cov_within`, `lkB_of_paperHyps_within`,
`lkB_of_paperHyps_unifHS`) are in `MLEJets.DeriveScoreWithin`. This module imports only `MLEJets.GaussianMorreyB` and
`AsymptoticStats.MorreyWithin` (not the `Exper`-level (d) chain `MLEJets.GaussianMorrey`), so that the Part 2/3
compositions (`Bridge/ComposeP2`, `Bridge/ComposeP3` and the leaf `MLEJets.GaussianD1P23`) can use it within their
import-path budget.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats Set
open scoped ENNReal

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}

/-- The cube `[-T,T]^q` (sup-norm ball). -/
abbrev qcube (q : ℕ) (T : ℝ) : Set (Fin q → ℝ) := Set.univ.pi fun _ : Fin q => Icc (-T) T

/-- **Score remainder, local first-derivative Gaussian form, at nuisance `η*`** (relative to `Zₙ = gScore Dm`,
`Γₙ = gInfo Dm`, whitened data `x`): there are fields `Mqₙ,ₐ(u)` (matrices), `cₙ,ₐ(u)` and derivative fields
`Mq'ₙ,ₐ(u)`, `c'ₙ,ₐ(u)` such that, for every `T` and eventually in `n`, on the cube `[-T,T]^q`:
`scₙ(u,η*)(x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙ u)ₐ) = ½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` and `Mqₙ,ₐ`, `cₙ,ₐ` are `C¹` within
the cube with derivatives `Mq'`, `c'` and symmetric matrices (`MatC1On`); for one `s > max 1 q` and every `a`, `T`:
`∫_{[-T,T]^q} ((2 tr Mq²)^{s/2} + |c|^s) → 0` and `∫_{[-T,T]^q} ∑ₖ ((2 tr (∂ₖMq)²)^{s/2} + |∂ₖc|^s) → 0`. -/
def Exper.ScoreCubeWithin (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (ηs : N) (s : ℝ) : Prop :=
  ∃ (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ),
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T, ∀ x,
      X.sc n u ηs x a - (gScore Dm n x a - (gInfo Dm n *ᵥ u) a) =
        (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, MatC1On (qcube q T) (Mq n a) (Mq' n a) (c n a) (c' n a)) ∧
    1 < s ∧ (q : ℝ) < s ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0)) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, ∑ k,
      chaosMom s (dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k)) (c' n a u (Pi.basisFun ℝ (Fin q) k)))
      atTop (𝓝 0))

/-- Geometry of the cube `[-T,T]^q`, `T > 0`: convex, measurable, positive finite volume, diameter `≤ 2T`. -/
lemma qcube_props {T : ℝ} (hT : 0 < T) :
    Convex ℝ (qcube q T) ∧ MeasurableSet (qcube q T) ∧ volume (qcube q T) ≠ 0 ∧ volume (qcube q T) ≠ ⊤ ∧
      ∀ x ∈ qcube q T, ∀ y ∈ qcube q T, ‖y - x‖ ≤ 2 * T := by
  have hKb : qcube q T = box (fun _ => -T) (2 * T) := cube_eq_box (ι := Fin q) T
  refine ⟨convex_pi fun _ _ => convex_Icc _ _, MeasurableSet.univ_pi fun _ => measurableSet_Icc, ?_, ?_, ?_⟩
  · rw [hKb]; exact volume_box_ne_zero _ (by positivity)
  · rw [hKb]; exact volume_box_ne_top _ _
  · intro x hx y hy
    rw [hKb] at hx hy
    exact norm_sub_le_of_mem_box (by positivity) hx hy

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion from the local cube condition** (generic form, data `x ~ N(0,I)`): if, for every `T`,
eventually in `n`, the remainder `scₙ(u,x)ₐ - (Zₙ(x)ₐ - (Γₙu)ₐ)` is the chaos `½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` on
`[-T,T]^q`, the fields are `MatC1On` the cube, and the moment integrals of the fields and of their derivatives along
the coordinate basis tend to `0` for one `s > max 1 q`, then `UnifScoreApprox` (by
`tendsto_measure_exists_whitenedQuad_within` on each cube). -/
theorem unifScoreApprox_of_cube_within {sc : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Mq' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ}
    {c : ℕ → Fin q → (Fin q → ℝ) → ℝ} {c' : ℕ → Fin q → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    (hrem : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T, ∀ x,
      sc n u x a - (Z n x a - (Γ n *ᵥ u) a) =
        (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u)
    (hreg : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, MatC1On (qcube q T) (Mq n a) (Mq' n a) (c n a) (c' n a))
    {s : ℝ} (hs1 : 1 < s) (hsq : (q : ℝ) < s)
    (hl0 : ∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0))
    (hl1 : ∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, ∑ k,
      chaosMom s (dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k)) (c' n a u (Pi.basisFun ℝ (Fin q) k)))
      atTop (𝓝 0)) :
    UnifScoreApprox (fun _ => multivariateGaussian 0 1) sc Z Γ := by
  intro T ε hε
  set T' : ℝ := max T 1
  have hT'0 : 0 < T' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨hKc, hKm, hK0, hKt, hKd⟩ := qcube_props (q := q) hT'0
  have hsk : (Module.finrank ℝ (Fin q → ℝ) : ℝ) < s := by rw [Module.finrank_fin_fun]; exact hsq
  have hone : ∀ n, (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) * 1 * (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)ᵀ = 1 :=
    fun n => by simp
  have ha : ∀ a, Tendsto (fun n => multivariateGaussian 0 (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)
      {x | ∃ u ∈ qcube q T',
        ε ≤ |(1 / 2) * (quadForm ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)ᵀ * Mq n a u * 1) x -
          (Mq n a u).trace) + c n a u|}) atTop (𝓝 0) := fun a =>
    tendsto_measure_exists_whitenedQuad_within volume (Pi.basisFun ℝ (Fin q)) (fun n => PosSemidef.one) hone
      hKc hKm hK0 hKt hKd ((hreg T').mono fun n hn => hn a) hs1 hsk (hl0 a T') (hl1 a T') hε
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => ha a
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hrem T'] with n hremn
  refine (measure_mono fun x hx => ?_).trans (measure_biUnion_finset_le Finset.univ _)
  obtain ⟨u, hu, hεu⟩ := hx
  have huK : u ∈ qcube q T' := mem_cube_of_norm_le (hu.trans (le_max_left _ _))
  have hex : ∃ a, ε ≤ |sc n u x a - (Z n x a - (Γ n *ᵥ u) a)| := by
    by_contra hne
    push Not at hne
    have : ‖sc n u x - (Z n x - Γ n *ᵥ u)‖ < ε := (pi_norm_lt_iff hε).2 fun a => by
      simpa [Real.norm_eq_abs] using hne a
    linarith
  obtain ⟨a, ha'⟩ := hex
  refine Set.mem_biUnion (Finset.mem_univ a) ⟨u, huK, ?_⟩
  rw [hremn a u huK x] at ha'
  simpa using ha'

/-- **The local score hypothesis gives the uniform score expansion** of `X.sc` at `η*` under `P₀` (same conclusion
as `Exper.ScoreCubeGaussianD1.unifScoreApprox`), by `unifScoreApprox_of_cube_within`. -/
theorem Exper.ScoreCubeWithin.unifScoreApprox (hX : IsGaussianExper X E Dm) {ηs : N} {s : ℝ}
    (h : X.ScoreCubeWithin Dm ηs s) :
    UnifScoreApprox (Pb X X.η₀) (fun n u ω => X.sc n u ηs ω) (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) := by
  obtain ⟨Mq, Mq', c, c', hrem, hreg, hs1, hsq, hl0, hl1⟩ := h
  have hZ : (fun n => X.Z n X.η₀) = gScore Dm := funext hX.Z_eq
  have hΓ : (fun n => X.Γ n X.η₀) = gInfo Dm := funext hX.Γ_eq
  rw [hX.pb_eq, hZ, hΓ]
  exact unifScoreApprox_of_cube_within hrem hreg hs1 hsq hl0 hl1

/-- The derivative `∑ₖ fₖ projₖ` of a function with first partials, applied to a basis vector. -/
lemma sum_smul_proj_basisFun (f : Fin q → ℝ) (k : Fin q) :
    (∑ i, f i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i) (Pi.basisFun ℝ (Fin q) k) =
      f k := by
  simp [Pi.basisFun_apply, Pi.single_apply]

/-- The continuous-linear-map field `u ↦ ∑ₖ fₖ(u) projₖ` is continuous if every `fₖ` is. -/
lemma continuous_sum_smul_proj' {f : Fin q → (Fin q → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun u => ∑ i, f i u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i :=
  continuous_finsetSum _ fun i _ => (hf i).smul continuous_const

/-- **The global form implies the local one**: `ScoreCubeGaussianD1 ⇒ ScoreCubeWithin` (same `s`). -/
theorem Exper.ScoreCubeGaussianD1.toWithin {ηs : N} {s : ℝ} (h : X.ScoreCubeGaussianD1 Dm ηs s) :
    X.ScoreCubeWithin Dm ηs s := by
  obtain ⟨Mq, Mq', c, c', hrem, hM, hc, hMs, hM's, hs1, hsq, hl0, hl1⟩ := h
  refine ⟨Mq, fun n a u i j => ∑ k, Mq' n a k u i j • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin q => ℝ) k, c, fun n a u => ∑ k, c' n a k u • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin q => ℝ) k, fun T => Eventually.of_forall fun n a u _ x => hrem n a x u,
    fun T => Eventually.of_forall fun n a => ?_, hs1, hsq, hl0, fun a T => ?_⟩
  · exact
      { deriv_mat := fun i j u _ => ((hM n a i j).2 u).hasFDerivWithinAt
        deriv_const := fun u _ => ((hc n a).2 u).hasFDerivWithinAt
        cont_mat := fun i j => (continuous_sum_smul_proj' fun k => (hM n a i j).1 k).continuousOn
        cont_const := (continuous_sum_smul_proj' fun k => (hc n a).1 k).continuousOn
        symm := fun u _ => hMs n a u
        symm' := fun u _ i j => by
          refine Finset.sum_congr rfl fun k _ => ?_
          have e := congrFun (congrFun (hM's n a k u) j) i
          simp only [transpose_apply] at e
          rw [← e] }
  · convert hl1 a T using 4 with n u
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · ext i j; simp [dirMat, Pi.single_apply]
    · exact sum_smul_proj_basisFun _ k

/-- The bound `φ_s(d) = (√(2d))^s + d^s` of the moment proxy. -/
noncomputable def momBound (s d : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * d)) ^ s + ENNReal.ofReal d ^ s

/-- `chaosMom s M c ≤ φ_s(d)` if `tr M² ≤ d` and `|c| ≤ d`. -/
lemma chaosMom_le_momBound {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {c s d : ℝ} (hs : 0 ≤ s)
    (hM : (M * M).trace ≤ d) (hc : |c| ≤ d) : chaosMom s M c ≤ momBound s d := by
  simp only [chaosMom, momBound]
  gcongr
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hc

/-- `φ_s(δₙ) → 0` if `δₙ → 0`, `s > 0`. -/
lemma tendsto_momBound {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => momBound s (δ n)) atTop (𝓝 0) := by
  have h1 : Continuous fun d : ℝ => ENNReal.ofReal (Real.sqrt (2 * d)) ^ s :=
    (ENNReal.continuous_rpow_const).comp
      (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))
  have h2 : Continuous fun d : ℝ => ENNReal.ofReal d ^ s :=
    (ENNReal.continuous_rpow_const).comp ENNReal.continuous_ofReal
  have := ((h1.add h2).tendsto 0).comp hδ
  simpa [momBound, Function.comp_def, ENNReal.zero_rpow_of_pos hs] using this

/-- **Uniformly small integrands have vanishing integrals** on a set of finite measure: if eventually
`Fₙ(w) ≤ bₙ` on `K` with `bₙ → 0`, then `∫_K Fₙ → 0`. -/
lemma tendsto_setLIntegral_of_unif_le {E : Type*} [MeasurableSpace E] (μ : Measure E) {K : Set E}
    (hK : μ K ≠ ⊤) {F : ℕ → E → ℝ≥0∞} {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, ∀ w ∈ K, F n w ≤ b n) :
    Tendsto (fun n => ∫⁻ w in K, F n w ∂μ) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => b n * μ K) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hb (Or.inr hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hF] with n hn
  calc ∫⁻ w in K, F n w ∂μ ≤ ∫⁻ _ in K, b n ∂μ :=
        setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall fun w hw => hn w hw)
    _ = b n * μ K := setLIntegral_const _ _

/-- **Uniform smallness gives vanishing moments**: on a set `K` of finite measure, if eventually
`tr(Mₙ(w)²) ≤ δₙ` and `|cₙ(w)| ≤ δₙ` for all `w ∈ K`, with `δₙ → 0` and `s > 0`, then
`∫_K ((2 tr Mₙ²)^{s/2} + |cₙ|^s) → 0`. -/
theorem tendsto_setLIntegral_chaosMom_of_unif {E : Type*} [MeasurableSpace E] (μ : Measure E) {K : Set E}
    (hK : μ K ≠ ⊤) {k : ℕ → ℕ} {M : ∀ n, E → Matrix (Fin (k n)) (Fin (k n)) ℝ} {c : ℕ → E → ℝ}
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {s : ℝ} (hs : 0 < s)
    (hb : ∀ᶠ n in atTop, ∀ w ∈ K, (M n w * M n w).trace ≤ δ n ∧ |c n w| ≤ δ n) :
    Tendsto (fun n => ∫⁻ w in K, chaosMom s (M n w) (c n w) ∂μ) atTop (𝓝 0) :=
  tendsto_setLIntegral_of_unif_le μ hK (tendsto_momBound hδ hs)
    (hb.mono fun _ hn w hw => chaosMom_le_momBound hs.le (hn w hw).1 (hn w hw).2)

/-- **Score remainder, uniform Hilbert–Schmidt form** (the matrix-level statement of the paper's proof of (b)): fields
`Mq`, `c` with derivatives `Mq'`, `c'` within cubes such that, for every `T`, eventually in `n`, the remainder identity
holds on `[-T,T]^q`, the fields are `C¹` within `[-T,T]^q` (`MatC1On`), and, with a rate `δₙ(T) → 0`, on the cube
`tr(Mq²) ≤ δ`, `|c| ≤ δ`, `tr((∂ₖMq)²) ≤ δ`, `|∂ₖc| ≤ δ` for all `a`, `k` (paper: `‖W_a(u) - B_a(0)‖_HS → 0`,
`sup|d_a| → 0`, and the corresponding bounds for the first derivatives). -/
def Exper.ScoreUnifHS (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (ηs : N) : Prop :=
  ∃ (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ),
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T, ∀ x,
      X.sc n u ηs x a - (gScore Dm n x a - (gInfo Dm n *ᵥ u) a) =
        (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, MatC1On (qcube q T) (Mq n a) (Mq' n a) (c n a) (c' n a)) ∧
    ∀ T : ℝ, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T,
      (Mq n a u * Mq n a u).trace ≤ δ n ∧ |c n a u| ≤ δ n ∧ ∀ k,
        (dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k) * dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k)).trace ≤
          δ n ∧ |c' n a u (Pi.basisFun ℝ (Fin q) k)| ≤ δ n

/-- **The uniform Hilbert–Schmidt form gives the local score condition** with `s = q + 2`
(`tendsto_setLIntegral_chaosMom_of_unif` on each cube). -/
theorem Exper.ScoreUnifHS.toWithin {ηs : N} (h : X.ScoreUnifHS Dm ηs) :
    X.ScoreCubeWithin Dm ηs (q + 2) := by
  obtain ⟨Mq, Mq', c, c', hrem, hreg, hb⟩ := h
  have hs : (0 : ℝ) < q + 2 := by positivity
  refine ⟨Mq, Mq', c, c', hrem, hreg, by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)], by linarith, fun a T => ?_,
    fun a T => ?_⟩
  · obtain ⟨δ, hδ, hev⟩ := hb T
    have hKt : volume (qcube q T) ≠ ⊤ := by
      rw [show qcube q T = box (fun _ => -T) (2 * T) from cube_eq_box (ι := Fin q) T]
      exact volume_box_ne_top _ _
    exact tendsto_setLIntegral_chaosMom_of_unif volume hKt hδ hs
      (hev.mono fun n hn u hu => ⟨(hn a u hu).1, (hn a u hu).2.1⟩)
  · obtain ⟨δ, hδ, hev⟩ := hb T
    have hKt : volume (qcube q T) ≠ ⊤ := by
      rw [show qcube q T = box (fun _ => -T) (2 * T) from cube_eq_box (ι := Fin q) T]
      exact volume_box_ne_top _ _
    have hb' : Tendsto (fun n => (Fintype.card (Fin q) : ℝ≥0∞) * momBound (q + 2) (δ n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_momBound hδ hs) (Or.inr (ENNReal.natCast_ne_top _))
    refine tendsto_setLIntegral_of_unif_le volume hKt hb' (hev.mono fun n hn u hu => ?_)
    calc ∑ k, chaosMom (q + 2) (dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k))
          (c' n a u (Pi.basisFun ℝ (Fin q) k)) ≤ ∑ _k : Fin q, momBound (q + 2) (δ n) :=
          Finset.sum_le_sum fun k _ => chaosMom_le_momBound hs.le ((hn a u hu).2.2 k).1 ((hn a u hu).2.2 k).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end GaussianLean.Skeleton.LK

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open GaussianLean.Skeleton.LK (qcube unifScoreApprox_of_cube_within)

namespace P2Model

variable {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}

/-- **Score remainder, local first-derivative Gaussian form, at nuisance `η`** (local version of
`P2Model.ScoreCubeGaussianD1`): the normalized score at `(u,η)` is `σₙ(u, z n)` (a.e.), and for every `T`, eventually in
`n`, on `[-T,T]^q`, `σₙ(u,x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙ u)ₐ) = ½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` with
`(Mq, c)` `MatC1On` the cube; moments of fields and derivatives on cubes tend to `0` for one `s > max 1 q`. -/
def ScoreCubeWithin (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (η : P2Vec r) (s : ℝ) : Prop :=
  ∃ (σ : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ))
    (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ),
    (∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ u : P2Vec q,
      M.score n u η ω = WithLp.toLp 2 (σ n (WithLp.ofLp u) (z n ω))) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T, ∀ x,
      σ n u x a - (gScore D n x a - (gInfo D n *ᵥ u) a) =
        (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, MatC1On (qcube q T) (Mq n a) (Mq' n a) (c n a) (c' n a)) ∧
    1 < s ∧ (q : ℝ) < s ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0)) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, ∑ k,
      chaosMom s (dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k)) (c' n a u (Pi.basisFun ℝ (Fin q) k)))
      atTop (𝓝 0))

variable {M} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion under `P₀` from the local hypothesis** (same conclusion as
`P2Model.ScoreCubeGaussianD1.unifScoreApprox`). -/
theorem ScoreCubeWithin.unifScoreApprox (hG : M.IsGaussian z E D) {η : P2Vec r} {s : ℝ}
    (h : M.ScoreCubeWithin z D η s) :
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  obtain ⟨σ, Mq, Mq', c, c', hσ, hrem, hreg, hs1, hsq, hl0, hl1⟩ := h
  have hU := unifScoreApprox_of_cube_within (sc := σ) (Z := gScore D) (Γ := gInfo D) hrem hreg hs1 hsq hl0 hl1
  intro T ε hε
  have hP : (fun n => (M.QM M.η0).map (z n)) = fun _ => multivariateGaussian 0 1 := funext hG.law
  have hU' := hU T ε hε
  rw [← hP] at hU'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU' (fun _ => zero_le) fun n => ?_
  refine (measure_mono_ae ?_).trans (Measure.le_map_apply (hG.z_meas n) _)
  filter_upwards [hσ n, hG.Z_eq n] with ω hσω hZω hω
  obtain ⟨v, hv, hεv⟩ := hω
  refine ⟨v, hv, ?_⟩
  have e : WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω) - (WithLp.ofLp (M.Z n M.η0 ω) - M.Γn n M.η0 *ᵥ v) =
      σ n v (z n ω) - (gScore D n (z n ω) - gInfo D n *ᵥ v) := by
    rw [hσω, hZω, hG.Γ_eq]
  rw [e] at hεv
  exact hεv

end P2Model

/-- **`P2LkMain.b_onestep` for Gaussian models from the local score hypothesis** (replaces
`p2LkMain_b_onestep_of_gaussian_D1`). -/
theorem p2LkMain_b_onestep_of_gaussian_within {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ) {s : ℝ}
    (hscore : ∀ ηs, M.HypC nobs ηs → M.ScoreCubeWithin z D ηs s)
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η :=
  p2LkMain_b_onestep_of_unif hG nobs (fun ηs hs => (hscore ηs hs).unifScoreApprox hG) hinfo htransfer

end GaussianLean.Skeleton

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open GaussianLean.Skeleton.LK (qcube unifScoreApprox_of_cube_within)

namespace P3Model

variable {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}

/-- **Score remainder, local first-derivative Gaussian form, at nuisance `η`** (local version of
`P3Model.ScoreCubeGaussianD1`): the normalized score at `(u,η)` is `σₙ(u, z n)` (a.e.), and for every `T`, eventually in
`n`, on `[-T,T]^q`, `σₙ(u,x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙ u)ₐ) = ½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` with
`(Mq, c)` `MatC1On` the cube; moments of fields and derivatives on cubes tend to `0` for one `s > max 1 q`. -/
def ScoreCubeWithin (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (η : P3Vec r) (s : ℝ) : Prop :=
  ∃ (σ : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ))
    (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ),
    (∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ u : P3Vec q,
      M.score n u η ω = WithLp.toLp 2 (σ n (WithLp.ofLp u) (z n ω))) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T, ∀ x,
      σ n u x a - (gScore D n x a - (gInfo D n *ᵥ u) a) =
        (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a, MatC1On (qcube q T) (Mq n a) (Mq' n a) (c n a) (c' n a)) ∧
    1 < s ∧ (q : ℝ) < s ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0)) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in qcube q T, ∑ k,
      chaosMom s (dirMat (Mq' n a u) (Pi.basisFun ℝ (Fin q) k)) (c' n a u (Pi.basisFun ℝ (Fin q) k)))
      atTop (𝓝 0))

variable {M} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion under `P₀` from the local hypothesis** (same conclusion as
`P3Model.ScoreCubeGaussianD1.unifScoreApprox`). -/
theorem ScoreCubeWithin.unifScoreApprox (hG : M.IsGaussian z E D) {η : P3Vec r} {s : ℝ}
    (h : M.ScoreCubeWithin z D η s) :
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  obtain ⟨σ, Mq, Mq', c, c', hσ, hrem, hreg, hs1, hsq, hl0, hl1⟩ := h
  have hU := unifScoreApprox_of_cube_within (sc := σ) (Z := gScore D) (Γ := gInfo D) hrem hreg hs1 hsq hl0 hl1
  intro T ε hε
  have hP : (fun n => (M.QM M.η0).map (z n)) = fun _ => multivariateGaussian 0 1 := funext hG.law
  have hU' := hU T ε hε
  rw [← hP] at hU'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU' (fun _ => zero_le) fun n => ?_
  refine (measure_mono_ae ?_).trans (Measure.le_map_apply (hG.z_meas n) _)
  filter_upwards [hσ n, hG.Z_eq n] with ω hσω hZω hω
  obtain ⟨v, hv, hεv⟩ := hω
  refine ⟨v, hv, ?_⟩
  have e : WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω) - (WithLp.ofLp (M.Z n M.η0 ω) - M.Γn n M.η0 *ᵥ v) =
      σ n v (z n ω) - (gScore D n (z n ω) - gInfo D n *ᵥ v) := by
    rw [hσω, hZω, hG.Γ_eq]
  rw [e] at hεv
  exact hεv

end P3Model

/-- **`P3LkMain.b_onestep` for Gaussian models from the local score hypothesis** (replaces
`p3LkMain_b_onestep_of_gaussian_D1`). -/
theorem p3LkMain_b_onestep_of_gaussian_within {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ) {s : ℝ}
    (hscore : ∀ ηs, M.HypC nobs ηs → M.ScoreCubeWithin z D ηs s)
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P3Vec q), P3OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η :=
  p3LkMain_b_onestep_of_unif hG nobs (fun ηs hs => (hscore ηs hs).unifScoreApprox hG) hinfo htransfer

end GaussianLean.Skeleton
