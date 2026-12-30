import MLEJets.GaussianEfficiency
import AsymptoticStats.UniformLAN

/-!
# Part (d1) of the likelihood theorem: expansion of maximizers (Gaussian experiments)

The conclusion of the skeleton's field `LikThm.d1` (`thm:lk-main`(d1) of `source/tool_lik.tex`): every maximizer
`(ûₙ, η̂ₙ)` of `Lₙ + Dₙ` over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`.

## The argument formalized (proof of (d), Step 4, in `sec:lk-proofd`)

The two points `(ûₙ, η̂ₙ)` and `(Γₙ⁻¹Zₙ, η̂ₙ)` share the nuisance `η̂ₙ`. So, with `η̂ₙ` plugged in, `ûₙ` maximizes over
`Uₙ` the random criterion
`Gₙ(u) = Lₙ(u,η̂ₙ) + Dₙ(u,η̂ₙ) - Lₙ(0,η̂ₙ) - Dₙ(0,η̂ₙ)`,
and the uniform expansion on compacts (d3), `sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ - ½uᵀΓₙu)| = o_P(1)`,
together with the admissibility of `Dₙ` (`DAdm`: `|Dₙ(u,η) - Dₙ(0,η)| ≤ ε‖u‖` on balls, eventually) gives the uniform
quadratic approximation of `Gₙ` (`AsymptoticStats.UnifQuadApprox`). The argmax theorem
(`AsymptoticStats.argmax_quadratic_of_isMaxOn_eventually`) then concludes, with `Zₙ = O_P(1)` and `ûₙ = O_P(1)`.

## Hypotheses: what is proved and what is assumed

* **Proved here (Gaussian)**: `Zₙ(η₀) = O_P(1)` under `P₀ = N(0,I)` from the exact score moments and the upper
  eigenvalue bound of `EigBdd` (`bddP_score_of_gaussian`); symmetry of `Γₙ(η₀) = gInfo`.
* **Named hypothesis (d3), paper-side analysis**: the uniform expansion on compacts, uniformly in the nuisance,
  `AsymptoticStats.UnifQuadApproxOn P₀ (Lₙ(u,η) - Lₙ(0,η)) Zₙ(η₀) Γₙ(η₀) H₁`. In `likThm_d1_of_gaussian` it is supplied
  in "uniform LAN on cubes" form (mixed partials in `u` of the remainder with a jointly measurable envelope uniform in
  `η ∈ H₁`, `AsymptoticStats.unifQuadApproxOn_of_cube_envelope`); the paper derives it in Step 3 from (c1)–(c4)
  pointwise in `η`, `lem:lk-sup` and hypercontractivity for the Lipschitz-in-`(u,η)` bound.
* **Named hypothesis `hrate`, paper-side analysis**: `ûₙ = O_P(1)` (Step 2 of the paper: the Kullback–Leibler lower
  bound Step 1, `lem:lk-sup` on unit cubes, hypercontractivity, and `L_n(0,η₁) = O_P(1)` by (c3)).
* `EigBdd Γₙ(η₀)` (part of (F4), so of `AllHyp`).

## Main results

* `bddP_score_of_gaussian`: `‖Zₙ(η₀)‖ = O_P(1)` under `P₀` for a Gaussian experiment with `EigBdd Γₙ(η₀)`.
* `d1_of_unifQuadApproxOn`: (d1) for any experiment, from (d3), `Zₙ = O_P(1)`, `hrate`, `EigBdd` and symmetry.
* `likThm_d1_of_gaussian`: (d1) for Gaussian experiments with explicit hypotheses (i) uniform LAN on cubes uniformly
  in `η ∈ H₁`, (ii) `hrate`, (iii) `EigBdd`; plus `H₁ ⊆ H` and balls `⊆ Uₙ`.
* `likThm_d1_field_of_gaussian`: the exact shape of the skeleton field `LikThm.d1` (quantified over `AllHyp`, `DAdm`,
  `MaxSel`), from the two named hypotheses (d3) and `hrate`, both as functions of the `AllHyp` data.
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Matrix ProbabilityTheory

variable {q : ℕ} {N : Type*}

/-! ### The score is `O_P(1)` -/

section Score

variable {m : ℕ → ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The diagonal entry of a matrix as a quadratic form: `quad Γ (eₐ) = Γₐₐ`. -/
lemma quad_single (Γ : Matrix (Fin q) (Fin q) ℝ) (a : Fin q) : quad Γ (Pi.single a 1) = Γ a a := by
  simp [quad, mulVec_single]

/-- **Tightness of the score** for a Gaussian experiment: if `quad Γₙ(η₀) x ≤ C (x ⬝ᵥ x)` eventually (the upper half of
`EigBdd`), then `‖Zₙ(η₀)‖ = O_P(1)` under `P₀ = N(0,I)` (Chebyshev: `E Zₙ,ₐ² = Γₙ,ₐₐ ≤ C`). -/
theorem bddP_score_of_gaussian (hX : IsGaussianExper X E Dm) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, quad (X.Γ n X.η₀) x ≤ C * (x ⬝ᵥ x)) :
    AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
  rw [hX.pb_eq]
  simp only [hX.Z_eq]
  refine AsymptoticStats.bddP_norm_iff.2 fun a => ?_
  have hint : ∀ n, Integrable (fun z => AsymptoticStats.gScore Dm n z a ^ 2) (multivariateGaussian 0 1) := by
    intro n
    have h := MemLp.const_mul ((AsymptoticStats.memLp_quadForm 1 (Dm n a) PosSemidef.one
      (hX.D_symm n a)).sub (memLp_const (Dm n a).trace)) (1 / 2 : ℝ)
    refine h.integrable_sq.congr (ae_of_all _ fun z => ?_)
    simp only [AsymptoticStats.gScore, Pi.sub_apply]
    ring
  refine AsymptoticStats.BddP.of_integral_sq_le
    (fun n => ((continuous_apply a).comp (AsymptoticStats.continuous_gScore Dm n)).measurable.aemeasurable)
    hint C ?_
  filter_upwards [hC] with n hn
  have h1 := AsymptoticStats.integral_gScore_mul Dm hX.D_symm n a a
  have h2 := hn (Pi.single a 1)
  rw [quad_single, hX.Γ_eq] at h2
  simp only [pow_two]
  rw [h1]
  simpa [dotProduct_single] using h2

end Score

/-! ### (d1) from the uniform expansion (d3) -/

section D1

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **(d1) from (d3)** (Step 4 of the proof of (d), for any experiment). Let `H₁ ⊆ H`, let every ball be eventually
contained in `Uₙ`, `Dₙ` admissible (`DAdm`), and `S = (ûₙ, η̂ₙ)` a selection of maximizers of `Lₙ + Dₙ` over `Uₙ × H₁`
(`MaxSel`, outer probability under `P₀`). Assume (d3) uniformly in `η ∈ H₁`
(`UnifQuadApproxOn P₀ (Lₙ(u,η) - Lₙ(0,η)) Zₙ Γₙ H₁`), `Zₙ = O_P(1)`, `ûₙ = O_P(1)` (`hrate`), `EigBdd Γₙ` and
eventual symmetry of `Γₙ` (at `η₀`). Then `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`. -/
theorem d1_of_unifQuadApproxOn {X : Exper Ω q N} {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hH₁ : H₁ ⊆ H)
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    {D : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D U H) {S : ∀ n, Ω n → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S)
    (hd3 : AsymptoticStats.UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
      (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁)
    (hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖))
    (hrate : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖(S n ω).1‖))
    (hEig : EigBdd (fun n => X.Γ n X.η₀)) (hsymm : ∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  set P := Pb X X.η₀
  -- the event where `S` fails to be a maximizer
  set Bad : ∀ n, Set (Ω n) := fun n =>
    {ω | ¬ IsMaxOn (fun u η => X.L n u η ω + D n u η) (U n) H₁ (S n ω)} with hBad
  have hBad0 : Tendsto (fun n => P n (Bad n)) atTop (𝓝 0) := hS
  -- the criterion with the selected nuisance plugged in
  set G0 : ∀ n, (Fin q → ℝ) → Ω n → ℝ := fun n u ω => X.L n u (S n ω).2 ω - X.L n 0 (S n ω).2 ω
  set G : ∀ n, (Fin q → ℝ) → Ω n → ℝ := fun n u ω =>
    X.L n u (S n ω).2 ω + D n u (S n ω).2 - (X.L n 0 (S n ω).2 ω + D n 0 (S n ω).2) with hG
  have hA0 : AsymptoticStats.UnifQuadApprox P G0 (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) := by
    refine hd3.comp_sel (ηs := fun n ω => (S n ω).2) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBad0 (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω h.2.1
  have hA : AsymptoticStats.UnifQuadApprox P G (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) := by
    refine hA0.of_close fun T ε hε => ?_
    have hε' : 0 < ε / (2 * (|T| + 1)) := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBad0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hD.2 T _ hε'] with n hn
    refine measure_mono fun ω ⟨u, hu, hεu⟩ hmax => ?_
    have hη : (S n ω).2 ∈ H := hH₁ hmax.2.1
    have h1 := hn u 0 hu (by simpa using (norm_nonneg u).trans hu) _ hη
    rw [sub_zero] at h1
    have e : G n u ω - G0 n u ω = D n u (S n ω).2 - D n 0 (S n ω).2 := by
      simp only [hG, G0]; ring
    rw [e] at hεu
    have hT : ‖u‖ ≤ |T| + 1 := hu.trans ((le_abs_self T).trans (le_add_of_nonneg_right zero_le_one))
    have h2 : ε / (2 * (|T| + 1)) * ‖u‖ ≤ ε / 2 := by
      calc ε / (2 * (|T| + 1)) * ‖u‖ ≤ ε / (2 * (|T| + 1)) * (|T| + 1) := by gcongr
        _ = ε / 2 := by field_simp
    linarith
  obtain ⟨c, C, hc, hev⟩ := hEig
  have hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ X.Γ n X.η₀ *ᵥ x :=
    hev.mono fun n hn x => (hn x).1
  have hU' : ∀ T : ℝ, ∀ᶠ n in atTop, {u : Fin q → ℝ | ‖u‖ ≤ T} ⊆ U n := fun T =>
    (hU T).mono fun n hn u hu => hn (mem_closedBall_zero_iff.2 hu)
  have hmax : Tendsto (fun n => P n {ω | ¬ ∀ u ∈ U n, G n u ω ≤ G n (S n ω).1 ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBad0 (fun _ => zero_le)
      fun n => measure_mono fun ω hω hmax => hω fun u hu => ?_
    have := hmax.2.2 u hu _ hmax.2.1
    simp only [hG]
    linarith
  exact AsymptoticStats.argmax_quadratic_of_isMaxOn_eventually hc hsymm hcoer hA hZ hU' hrate hmax

end D1

/-! ### Gaussian experiments -/

section Gaussian

variable {m : ℕ → ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **(d1) for Gaussian experiments, from (d3), `hrate` and `EigBdd`.** For a whitened Gaussian experiment
(`IsGaussianExper X E Dm`, so `P₀ = N(0,I)`, `Zₙ = gScore`, `Γₙ = gInfo`), the score is `O_P(1)` and `Γₙ` symmetric, so
`d1_of_unifQuadApproxOn` applies with only (d3), `hrate` and `EigBdd` left as hypotheses. -/
theorem d1_of_gaussian_of_unifQuadApproxOn (hX : IsGaussianExper X E Dm) {U : ℕ → Set (Fin q → ℝ)}
    {H H₁ : Set N} (hH₁ : H₁ ⊆ H) (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    {D : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D U H)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S)
    (hd3 : AsymptoticStats.UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
      (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁)
    (hrate : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖(S n ω).1‖))
    (hEig : EigBdd (fun n => X.Γ n X.η₀)) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, C, _, hev⟩ := hEig
    exact bddP_score_of_gaussian hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [hX.Γ_eq]; exact AsymptoticStats.gInfo_transpose Dm n
  exact d1_of_unifQuadApproxOn hH₁ hU hD hS hd3 hZ hrate hEig hsymm

/-- **`thm:lk-main`(d1) for Gaussian experiments, explicit hypotheses.** Let `X` be a whitened Gaussian experiment,
`H₁ ⊆ H`, every ball eventually in `Uₙ`, `Dₙ` admissible on `Uₙ × H` and `S = (ûₙ, η̂ₙ)` a selection of maximizers of
`Lₙ + Dₙ` over `Uₙ × H₁` under `P₀`. Assume

* (i) **uniform LAN on cubes, uniformly in `η ∈ H₁`**: the remainder
  `Rₙ(u,η) = Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ - ½uᵀΓₙu)` (`Zₙ, Γₙ` at `η₀`) has mixed partials `Fₙ S η` in `u`
  (`HasMixedPartials` for each `n, η, ω`), dominated for `η ∈ H₁` by a jointly measurable envelope `Bₙ S(ω,u)` with
  `∑_S ∫_{[-T,T]^S} E₀ Bₙ S(u_S,0) du_S → 0` for every `T` (this is the cube form of (d3); paper-side analysis);
* (ii) `hrate`: `ûₙ = O_P(1)` under `P₀` (Step 2 of the paper, from Step 1 / (K) and `lem:lk-sup`; paper-side);
* (iii) `EigBdd Γₙ(η₀)`.

Then `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`, the conclusion of the skeleton's `LikThm.d1`. -/
theorem likThm_d1_of_gaussian (hX : IsGaussianExper X E Dm) {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hH₁ : H₁ ⊆ H) (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    {D : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D U H)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S)
    -- (i) uniform LAN on cubes, uniformly in `η ∈ H₁`
    {F : ∀ n, Finset (Fin q) → N → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n η ω u, F n ∅ η ω u =
      (X.L n u η ω - X.L n 0 η ω) - AsymptoticStats.quadCrit (X.Γ n X.η₀) (X.Z n X.η₀ ω) u)
    (hF : ∀ n η ω, AsymptoticStats.HasMixedPartials fun S => F n S η ω)
    {B : ∀ n, Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ENNReal}
    (hBm : ∀ n S, Measurable (Function.uncurry (B n S)))
    (hB : ∀ n S, ∀ η ∈ H₁, ∀ ω v, ‖F n S η ω v‖ₑ ≤ B n S ω v)
    (hlim : ∀ T : ℝ, Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ∫⁻ ω, B n S ω v ∂(Pb X X.η₀ n)) ∂AsymptoticStats.cubeMeasure T) 0) atTop (𝓝 0))
    -- (ii) the rate
    (hrate : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖(S n ω).1‖))
    -- (iii) eigenvalue bounds
    (hEig : EigBdd (fun n => X.Γ n X.η₀)) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  have : ∀ n, SFinite (Pb X X.η₀ n) := by
    rw [hX.pb_eq]; infer_instance
  exact d1_of_gaussian_of_unifQuadApproxOn hX hH₁ hU hD hS
    (AsymptoticStats.unifQuadApproxOn_of_cube_envelope hrem hF hBm hB hlim) hrate hEig

/-- **The skeleton field `LikThm.d1` for Gaussian experiments**, in its exact shape, from two named hypotheses
(both paper-side analysis; everything else — `H₁ ⊆ H`, balls `⊆ Uₙ`, `EigBdd` — is extracted from `AllHyp`):

* `hd3` (`thm:lk-main`(d3), uniform expansion on compacts, restricted to `H₁`): under `AllHyp`,
  `UnifQuadApproxOn P₀ (Lₙ(u,η) - Lₙ(0,η)) Zₙ Γₙ H₁` (it can be supplied in cube form by
  `AsymptoticStats.unifQuadApproxOn_of_cube_envelope`);
* `hrate` (Step 2 of the proof of (d)): under `AllHyp`, for admissible `D` and every selection of maximizers of
  `Lₙ + Dₙ` over `Uₙ × H₁`, `ûₙ = O_P(1)` under `P₀`. -/
theorem likThm_d1_field_of_gaussian [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (R : Rep q N d) (hX : IsGaussianExper X E Dm)
    (hd3 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      AsymptoticStats.UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
        (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁)
    (hrate : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S →
        AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖(S n ω).1‖)) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel (fun n u η ω => X.L n u η ω + D n u η) (Pb X X.η₀) U H₁ S →
        ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  intro U 𝒰 H H₁ hAll D hD S hS
  have hP := hAll.1
  exact d1_of_gaussian_of_unifQuadApproxOn hX hP.2.2.2.2.2.2.2.2.1 hP.2.2.1 hD hS (hd3 U 𝒰 H H₁ hAll)
    (hrate U 𝒰 H H₁ hAll D hD S hS) hAll.2.2.2.2.1.1

end Gaussian

end GaussianLean.Skeleton.LK
