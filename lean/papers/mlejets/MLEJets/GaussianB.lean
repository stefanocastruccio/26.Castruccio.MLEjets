import MLEJets.GaussianP2
import MLEJets.GaussianP3
import MLEJets.GaussianD1
import AsymptoticStats.UniformScore

/-!
# Part (b) of `thm:lk-main` for Gaussian models: uniform score expansion and the one-step estimator

Gaussian instances of the conclusions of `P2LkMain.b_unif`, `P2LkMain.b_onestep` (Part 2 skeleton,
`MLEJets.Skeleton.Part2`), of `P3LkMain.b_onestep` (Part 3) and of the field `LikThm.b` (tools skeleton,
`MLEJets.Skeleton.Tools`), from
`AsymptoticStats.UniformScore` (`source/tool_lik.tex`, `thm:lk-main`(b), proof in `sec:lk-proofab`).

## Hypotheses

* **Score remainder on cubes** (`P2Model.ScoreCubeGaussian M z D η`): the normalized score at nuisance `η` is a function
  `σₙ(u, ·)` of the whitened data `z n` (law `N(0,I)` under `P₀`), and every mixed partial in `u` of every coordinate of
  the remainder `rₙ(u) = σₙ(u) - Zₙ + Γₙu` (`Zₙ = gScore D n`, `Γₙ = gInfo D n` at `η₀`) is a centred Gaussian quadratic
  form plus a deterministic term, `∂_S rₙ,ₐ(u)(x) = ½(xᵀMₙ,ₐ,S(u)x - tr Mₙ,ₐ,S(u)) + cₙ,ₐ,S(u)`, `Mₙ,ₐ,S(u)` symmetric,
  with `∑_S ∫_{[-T,T]^S} (√(2 tr Mₙ,ₐ,S²) + |cₙ,ₐ,S|)(u_S,0) du_S → 0` for every `a`, `T`. In the paper
  (`sec:lk-proofab`, "Score") `Mₙ,ₐ,∅(u) = W_a(u) - B_a(0)` (transported to the whitened coordinates) and
  `cₙ,ₐ,∅(u) = d_a(u)`; the conditions are `‖W_a(u) - B_a(0)‖_HS → 0`, `|d_a(u)| → 0` and boundedness of the
  derivatives (`‖∂_S W_a‖_HS ≤ C`) — here they are required to tend to zero in the integrated sense on cubes, which is
  what the elementary Sobolev bound `AsymptoticStats.SupBound` needs (it replaces `lem:lk-sup` + hypercontractivity).
* **Information remainder on cubes** (`P2Model.InfoCube M η`): deterministic mixed partials `Gₙ,ᵢⱼ,S` of
  `(ΔIₙ(u,η)Δ - Γₙ)ᵢⱼ` with `∑_S ∫_{[-T,T]^S} |Gₙ,ᵢⱼ,S(u_S,0)| du_S → 0`; it gives `P2Model.InfoUnif M η`
  (`sup_{|u|≤T} |ΔIₙ(u,η)Δ - Γₙ| → 0`, entrywise), which may also be assumed directly.
* For `b_onestep`: the two conditions at every `η*` satisfying the hypotheses of (c) (relative to `Zₙ(η₀)`, `Γₙ(η₀)`:
  this packages the paper's "uniform expansion at the base point `(ϑ₀,η*)`" together with (c1)–(c3)), and the transfer
  (c5) `Expand T η₀ → Expand T η` (paper-side: Le Cam's third lemma).

## Main results

* `norm_P2Vec_le_ofLp`, `tendstoInMeasure_of_convP_ofLp`, `bddP_ofLp_of_P2OP`, `bddP_comp_of_map_law`: bridges.
* `P2Model.ScoreCubeGaussian.unifScoreApprox`: sup-norm uniform score expansion under `P₀`.
* `P2Model.ScoreCubeGaussian.b_unif_score`: the first clause of `P2LkMain.b_unif` (Euclidean norms).
* `P2Model.InfoCube.infoUnif`: the second clause.
* `p2LkMain_b_unif_of_gaussian`: the conclusion of `P2LkMain.b_unif`.
* `p2_expand_oneStep_of_gaussian`: `Expand T η₀` for the guarded one-step estimator of `IsOneStep`.
* `p2LkMain_b_onestep_of_gaussian`: the conclusion of `P2LkMain.b_onestep`.
* Part 3 analogues: `P3Model.ScoreCubeGaussian`, `P3Model.InfoUnif`, `P3Model.ScoreCubeGaussian.unifScoreApprox`,
  `P3Model.p3_expand_oneStep_of_gaussian`, `p3LkMain_b_onestep_of_gaussian` (the conclusion of `P3LkMain.b_onestep`).
* Tools skeleton (`Exper`, whose score field `sc` and information field `I` feed the concrete one-step estimator
  `LK.oneStepEst` of `MLEJets.Skeleton.Tools`): `LK.Exper.InfoUnif`, `LK.Exper.ScoreCubeGaussian` (the named
  hypotheses for `Exper`), `LK.unifScoreApprox_of_cube_gaussian_exper`, `LK.Exper.ScoreCubeGaussian.unifScoreApprox`,
  `LK.convP_Ihat_sub_of_infoUnif` (admissibility `Î - Iₙ(T̃,η*) = o_P(1)` reduces to `Î - Γₙ(η₀) = o_P(1)`),
  `LK.expandsUnder_oneStepEst_of_unif` (any experiment), `LK.expandsUnder_oneStepEst_of_gaussian`, and
  `LK.likThm_b_of_gaussian`: the field `LikThm.b`.
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats

/-! ### Bridges between `P2Vec q` (Euclidean) and `Fin q → ℝ` (sup norm) -/

section Bridges

variable {q : ℕ}

/-- `‖w‖ ≤ (q+1)‖w‖_∞` for `w ∈ ℝ^q` (Euclidean vs. sup norm). -/
lemma norm_P2Vec_le_ofLp (w : P2Vec q) : ‖w‖ ≤ (q + 1) * ‖WithLp.ofLp w‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∀ i, ‖w i‖ ^ 2 ≤ ‖WithLp.ofLp w‖ ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp w) i) 2
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin q, ‖WithLp.ofLp w‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = q * ‖WithLp.ofLp w‖ ^ 2 := by simp
    _ ≤ ((q + 1) * ‖WithLp.ofLp w‖) ^ 2 := by nlinarith [sq_nonneg ‖WithLp.ofLp w‖]

/-- `‖toLp x‖² = x ⬝ᵥ x`. -/
lemma norm_toLp_sq (x : Fin q → ℝ) : ‖(WithLp.toLp 2 x : P2Vec q)‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [dotProduct, pow_two]

/-- `P2qf A (toLp x) = x ⬝ᵥ A x`. -/
lemma P2qf_toLp (A : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    P2qf A (WithLp.toLp 2 x) = x ⬝ᵥ A *ᵥ x := rfl

/-- `ofLp (P2act A w) = A *ᵥ ofLp w`. -/
lemma ofLp_P2act (A : Matrix (Fin q) (Fin q) ℝ) (w : P2Vec q) :
    WithLp.ofLp (P2act A w) = A *ᵥ WithLp.ofLp w := by
  ext i; simp [P2act_apply, mulVec, dotProduct]

/-- Coercivity on `Fin q → ℝ` from the eigenvalue bounds `P2EigIn A c C`. -/
lemma coercive_of_P2EigIn {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (h : P2EigIn A c C) (x : Fin q → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have := (h (WithLp.toLp 2 x)).1
  rwa [norm_toLp_sq, P2qf_toLp] at this

/-- Diagonal entries from the eigenvalue bounds: `A a a ≤ C`. -/
lemma diag_le_of_P2EigIn {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (h : P2EigIn A c C) (a : Fin q) :
    A a a ≤ C := by
  have := (h (WithLp.toLp 2 (Pi.single a 1))).2
  rw [norm_toLp_sq, P2qf_toLp] at this
  simpa [mulVec_single, dotProduct_single] using this

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `o_P(1)` of the sup norm of the coordinates gives convergence in measure to `0` in `P2Vec q`. -/
theorem tendstoInMeasure_of_convP_ofLp (μ : Measure Ω) {X : ℕ → Ω → P2Vec q}
    (h : ConvP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖WithLp.ofLp (X n ω)‖)) :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hq : (0 : ℝ) < q + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / (q + 1)) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  change ε ≤ ‖X n ω - 0‖ at hω
  rw [sub_zero] at hω
  change ε / (q + 1) ≤ |‖WithLp.ofLp (X n ω)‖|
  rw [abs_norm, div_le_iff₀ hq]
  linarith [norm_P2Vec_le_ofLp (X n ω)]

/-- `P2OP` is `O_P(1)` of the Euclidean norm. -/
theorem bddP_of_P2OP (μ : Measure Ω) {X : ℕ → Ω → P2Vec q} (h : P2OP μ X) :
    BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖X n ω‖) := by
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hne
  · exact ⟨0, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨K, hK⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hne)
  refine ⟨K, hK.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) (by rwa [ENNReal.ofReal_toReal hne] at hn)⟩
  change K < |‖X n ω‖| at hω
  rwa [abs_norm] at hω

/-- `P2OP` (Euclidean norm) gives `O_P(1)` of the sup norm of the coordinates. -/
theorem bddP_ofLp_of_P2OP (μ : Measure Ω) {X : ℕ → Ω → P2Vec q} (h : P2OP μ X) :
    BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖WithLp.ofLp (X n ω)‖) :=
  (bddP_of_P2OP μ h).of_abs_le fun n ω => by
    rw [abs_norm, abs_norm]; exact norm_ofLp_le_P2Vec _

/-- **Pullback of `O_P(1)`** along a.e.-measurable maps, as `convP_comp_of_map`. -/
theorem bddP_comp_of_map_law (μ : Measure Ω) {F : ℕ → Type*} [∀ n, MeasurableSpace (F n)]
    {z : ∀ n, Ω → F n} (hz : ∀ n, AEMeasurable (z n) μ) {X : ∀ n, F n → ℝ}
    (h : BddP (fun n => μ.map (z n)) X) :
    BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => X n (z n ω)) := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  exact ⟨K, hK.mono fun n hn => (Measure.le_map_apply (hz n) {x | K < |X n x|}).trans hn⟩

end Bridges

/-! ### The Gaussian hypotheses and the uniform expansion (`b_unif`) -/

namespace P2Model

variable {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}

/-- **Score remainder on cubes, Gaussian form, at nuisance `η`** (relative to `Zₙ = gScore D n`, `Γₙ = gInfo D n`, the
score and information at `η₀`, under `P₀`, whitened data `z n`). There are `σ`, `F`, `Mq`, `c` such that:
the normalized score at `(u, η)` is `σₙ(u, z n)` (a.e., simultaneously for all `u`); `Fₙ,ₐ,S` are mixed partials
(jointly measurable) of the `a`-th coordinate of `rₙ(u) = σₙ(u) - (Zₙ - Γₙu)`; each is `½(xᵀMx - tr M) + c` with
`M = Mqₙ,ₐ,S(v)` symmetric and `c = cₙ,ₐ,S(v)` deterministic; and
`∑_S ∫_{[-T,T]^S} (√(2 tr M²) + |c|)(u_S,0) du_S → 0` for every `a` and `T`. -/
def ScoreCubeGaussian (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (η : P2Vec r) : Prop :=
  ∃ (σ : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ))
    (F : ∀ n, Fin q → Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ)
    (Mq : ∀ n, Fin q → Finset (Fin q) → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (c : ℕ → Fin q → Finset (Fin q) → (Fin q → ℝ) → ℝ),
    (∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ u : P2Vec q,
      M.score n u η ω = WithLp.toLp 2 (σ n (WithLp.ofLp u) (z n ω))) ∧
    (∀ n a x u, F n a ∅ x u = σ n u x a - (gScore D n x a - (gInfo D n *ᵥ u) a)) ∧
    (∀ n a x, HasMixedPartials fun S => F n a S x) ∧
    (∀ n a S, Measurable (Function.uncurry (F n a S))) ∧
    (∀ n a S v, (Mq n a S v)ᵀ = Mq n a S v) ∧
    (∀ n a S x v, F n a S x v =
      (1 / 2) * (GaussianLean.quadForm (Mq n a S v) x - (Mq n a S v).trace) + c n a S v) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ENNReal.ofReal (Real.sqrt (2 * (Mq n a S v * Mq n a S v).trace)) +
        ‖c n a S v‖ₑ) ∂cubeMeasure T) 0) atTop (𝓝 0))

/-- **Uniform information approximation at nuisance `η`** (relative to `Γₙ = Γₙ(η₀)`): for every `T` and `ε > 0`,
eventually `|(ΔIₙ(u,η)Δ - Γₙ)ᵢⱼ| ≤ ε` for all `|u| ≤ T` and all `i, j`. -/
def InfoUnif (η : P2Vec r) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → ∀ i j,
    |(P2norm (M.Δ n) (M.Info n u η) - M.Γn n M.η0) i j| ≤ ε

/-- **Information remainder on cubes at nuisance `η`** (deterministic): mixed partials `Gₙ,ᵢⱼ,S` of
`v ↦ (ΔIₙ(v,η)Δ - Γₙ)ᵢⱼ` with `∑_S ∫_{[-T,T]^S} |Gₙ,ᵢⱼ,S(v_S,0)| dv_S → 0` for all `i, j, T`. -/
def InfoCube (η : P2Vec r) : Prop :=
  ∃ G : ℕ → Fin q → Fin q → Finset (Fin q) → (Fin q → ℝ) → ℝ,
    (∀ n i j v, G n i j ∅ v = (P2norm (M.Δ n) (M.Info n (WithLp.toLp 2 v) η) - M.Γn n M.η0) i j) ∧
    (∀ n i j, HasMixedPartials (G n i j)) ∧
    ∀ i j (T : ℝ), Tendsto (fun n => cubeBound (G n i j) T) atTop (𝓝 0)

variable {M}

/-- **Information cube bounds give the uniform information approximation** (deterministic Sobolev bound on cubes,
`AsymptoticStats.ofReal_abs_le_sum_lmarginal_cube`). -/
theorem InfoCube.infoUnif {η : P2Vec r} (h : M.InfoCube η) : M.InfoUnif η := by
  obtain ⟨G, hG0, hG, hlim⟩ := h
  intro T ε hε
  have hev : ∀ᶠ n in atTop, ∀ i j, cubeBound (G n i j) T < ENNReal.ofReal ε := by
    simp only [Filter.eventually_all]
    exact fun i j => (tendsto_order.1 (hlim i j T)).2 _ (ENNReal.ofReal_pos.2 hε)
  filter_upwards [hev] with n hn u hu i j
  have hcube := mem_cube_of_norm_le ((norm_ofLp_le_P2Vec u).trans hu)
  have h1 := (ofReal_abs_le_sum_lmarginal_cube (hG n i j) hcube).trans_lt (hn i j)
  rw [hG0, WithLp.toLp_ofLp] at h1
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).1 h1).le

variable {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion under `P₀`, sup norms** (`unifScoreApprox_of_cube_gaussian` transported along the
whitened data `z n`): for a Gaussian model and the score at nuisance `η`,
`sup_{‖v‖_∞≤T} ‖sₙ(v,η) - (Zₙ(η₀) - Γₙ(η₀)v)‖_∞ = o_P(1)` under `P₀`. -/
theorem ScoreCubeGaussian.unifScoreApprox (hG : M.IsGaussian z E D) {η : P2Vec r}
    (h : M.ScoreCubeGaussian z D η) :
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  obtain ⟨σ, F, Mq, c, hσ, hrem, hF, hmeas, hM, hFeq, hlim⟩ := h
  have hU := unifScoreApprox_of_cube_gaussian (s := σ) (Z := gScore D) (Γ := gInfo D) hrem hF hmeas hM hFeq hlim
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

/-- **First clause of `P2LkMain.b_unif`** for a Gaussian model (Euclidean norms):
`P₀(∃ u, |u| ≤ T, ε ≤ |sₙ(u,η) - Zₙ + Γₙu|) → 0`. -/
theorem ScoreCubeGaussian.b_unif_score (hG : M.IsGaussian z E D) {η : P2Vec r}
    (h : M.ScoreCubeGaussian z D η) (T : ℝ) :
    ∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P2Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u η ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u‖}) atTop (𝓝 0) := by
  intro ε hε
  have hq : (0 : ℝ) < q + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.unifScoreApprox hG) T (ε / (q + 1)) (by positivity)) (fun _ => zero_le) fun n => ?_
  refine measure_mono fun ω ⟨u, hu, hεu⟩ => ⟨WithLp.ofLp u, (norm_ofLp_le_P2Vec u).trans hu, ?_⟩
  have e : WithLp.ofLp (M.score n (WithLp.toLp 2 (WithLp.ofLp u)) η ω) -
      (WithLp.ofLp (M.Z n M.η0 ω) - M.Γn n M.η0 *ᵥ WithLp.ofLp u) =
      WithLp.ofLp (M.score n u η ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u) := by
    rw [WithLp.toLp_ofLp, WithLp.ofLp_add, WithLp.ofLp_sub, ofLp_P2act]; abel
  rw [e, div_le_iff₀ hq]
  linarith [norm_P2Vec_le_ofLp (M.score n u η ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u)]

end P2Model

/-- **`P2LkMain.b_unif` holds for Gaussian models**: if `M` is a whitened Gaussian model at `η₀` with the score
remainder on cubes at `η₀` (`ScoreCubeGaussian M z D M.η0`) and the uniform information approximation at `η₀`
(`InfoUnif M M.η0`, e.g. from `InfoCube`), then the conclusion of `P2LkMain.b_unif` holds (the premise
`M.Local nobs` is not used). -/
theorem p2LkMain_b_unif_of_gaussian {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (hscore : M.ScoreCubeGaussian z D M.η0) (hinfo : M.InfoUnif M.η0)
    (nobs : ℕ → ℝ) :
    M.Local nobs → ∀ T : ℝ,
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P2Vec q, ‖u‖ ≤ T ∧
        ε ≤ ‖M.score n u M.η0 ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u‖}) atTop (𝓝 0)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → ∀ i j,
        |(P2norm (M.Δ n) (M.Info n u M.η0) - M.Γn n M.η0) i j| ≤ ε) :=
  fun _ T => ⟨hscore.b_unif_score hG T, fun ε hε => hinfo T ε hε⟩

/-! ### The one-step estimator (`b_onestep`) -/

namespace P2Model

variable {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The score at `η₀` of a Gaussian model is `O_P(1)` under `P₀` (sup norm of the coordinates) when the diagonal of
`Γₙ(η₀)` is eventually bounded. -/
theorem IsGaussian.bddP_Z (hG : M.IsGaussian z E D) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ a, M.Γn n M.η0 a a ≤ C) :
    BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖WithLp.ofLp (M.Z n M.η0 ω)‖) := by
  have h := bddP_gScore D hG.D_symm (C := C) (hC.mono fun n hn a => by rw [← hG.Γ_eq]; exact hn a)
  have hP : (fun n => (M.QM M.η0).map (z n)) = fun _ => multivariateGaussian 0 1 := funext hG.law
  rw [← hP] at h
  refine (bddP_comp_of_map_law (M.QM M.η0) hG.z_meas h).of_abs_le_ae (Eventually.of_forall fun n => ?_)
  filter_upwards [hG.Z_eq n] with ω hω
  rw [hω]

/-- Version of `p2_expand_oneStep_of_gaussian` taking the uniform score expansion (`UnifScoreApprox`)
directly instead of `ScoreCubeGaussian` (any route, e.g. the first-derivative hypothesis `ScoreCubeGaussianD1` of
`MLEJets.GaussianMorrey`). -/
theorem p2_expand_oneStep_of_unif (hG : M.IsGaussian z E D) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn (M.Γn n M.η0) c C) {ηs : P2Vec r}
    (hs : UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0))
    (hinfo : M.InfoUnif ηs) {calU : ℕ → Set (P2Vec q)}
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n)
    {ut : ℕ → M.Ω → P2Vec q} {Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ} {T : ℕ → M.Ω → P2Vec q}
    (hut : P2OP (M.QM M.η0) ut) (hadm : M.AdmissibleI ηs ut Ihat) (hT : M.IsOneStep ηs calU ut Ihat T) :
    M.Expand T M.η0 := by
  set P : ∀ _ : ℕ, Measure M.Ω := fun _ => M.QM M.η0
  have hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ M.Γn n M.η0 *ᵥ x :=
    hEig.mono fun n hn => coercive_of_P2EigIn hn
  have hZ := hG.bddP_Z (hEig.mono fun n hn a => diag_le_of_P2EigIn hn a)
  have hut' := bddP_ofLp_of_P2OP (M.QM M.η0) hut
  -- the information estimate, normalized
  have hI : ∀ i j, ConvP (Ω := fun _ => M.Ω) P
      (fun n ω => P2norm (M.Δ n) (Ihat n ω) i j - M.Γn n M.η0 i j) := by
    intro i j
    have h1 : ConvP (Ω := fun _ => M.Ω) P (fun n ω => P2norm (M.Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j) :=
      (convP_const_iff_tendstoInMeasure _ _).2 (hadm i j)
    have h2 : ConvP (Ω := fun _ => M.Ω) P
        (fun n ω => (P2norm (M.Δ n) (M.Info n (ut n ω) ηs) - M.Γn n M.η0) i j) :=
      convP_apply_of_unif (f := fun n u => (P2norm (M.Δ n) (M.Info n u ηs) - M.Γn n M.η0) i j)
        (fun T ε hε => (hinfo T ε hε).mono fun n hn u hu => hn u hu i j)
        (bddP_of_P2OP (M.QM M.η0) hut)
    refine (h1.add h2).congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [P2norm_sub]; simp only [Matrix.sub_apply]; ring_nf
  -- the guards are negligible
  have hU : ∀ R : ℝ, ∀ᶠ n in atTop, {u : P2Vec q | ‖u‖ ≤ R} ⊆ calU n := fun R =>
    (hballs R).mono fun n hn u hu => hn (mem_closedBall_zero_iff.2 hu)
  have hg1 := tendsto_measure_not_mem_of_bddP (P := P) hU (bddP_of_P2OP (M.QM M.η0) hut)
  have hg2 := tendsto_measure_det_eq_zero (P := P) (Ihat := fun n ω => P2norm (M.Δ n) (Ihat n ω)) hc hcoer hI
  have hg := hg1.add hg2
  rw [add_zero] at hg
  have hT' : Tendsto (fun n => P n {ω | WithLp.ofLp (T n ω) ≠ WithLp.ofLp (ut n ω) +
      (P2norm (M.Δ n) (Ihat n ω))⁻¹ *ᵥ WithLp.ofLp (M.score n (WithLp.toLp 2 (WithLp.ofLp (ut n ω))) ηs ω)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
    obtain ⟨h1, h2⟩ := hne
    have hdet : (Ihat n ω).det ≠ 0 := by
      intro h0
      apply h2
      simp [P2norm, Matrix.det_mul, h0]
    apply hω
    rw [hT n ω, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, hdet⟩), WithLp.ofLp_add, ofLp_P2act, WithLp.toLp_ofLp]
  have hmain := oneStep_expansion_of_eq (P := P) (T := fun n ω => WithLp.ofLp (T n ω)) hc hcoer hs hZ hut' hI hT'
  refine tendstoInMeasure_of_convP_ofLp (M.QM M.η0) (hmain.congr_abs (Eventually.of_forall fun n =>
    ae_of_all _ fun ω => ?_))
  rw [WithLp.ofLp_sub, ofLp_P2act]

/-- **`Expand T η₀` for the guarded one-step estimator** of a Gaussian model (`thm:lk-main`(b), one-step part, under
`P₀`). Hypotheses: eigenvalues of `Γₙ(η₀)` in `[c,C]` (from (F4)); the score remainder on cubes at `η*`
(`ScoreCubeGaussian M z D ηs`); the uniform information approximation at `η*` (`InfoUnif M ηs`); every ball eventually
in `𝒰ₙ`; the pilot `ũₙ = O_P(1)` under `P₀`; `Î` admissible (`AdmissibleI`); `T` the one-step estimator
(`IsOneStep`). -/
theorem p2_expand_oneStep_of_gaussian (hG : M.IsGaussian z E D) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn (M.Γn n M.η0) c C) {ηs : P2Vec r}
    (hscore : M.ScoreCubeGaussian z D ηs) (hinfo : M.InfoUnif ηs) {calU : ℕ → Set (P2Vec q)}
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n)
    {ut : ℕ → M.Ω → P2Vec q} {Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ} {T : ℕ → M.Ω → P2Vec q}
    (hut : P2OP (M.QM M.η0) ut) (hadm : M.AdmissibleI ηs ut Ihat) (hT : M.IsOneStep ηs calU ut Ihat T) :
    M.Expand T M.η0 :=
  p2_expand_oneStep_of_unif hG hc hEig (hscore.unifScoreApprox hG) hinfo hballs hut hadm hT

end P2Model

/-- Version of `p2LkMain_b_onestep_of_gaussian` taking the uniform score expansion (`UnifScoreApprox`)
directly instead of `ScoreCubeGaussian` (any route, e.g. the first-derivative hypothesis `ScoreCubeGaussianD1` of
`MLEJets.GaussianMorrey`). -/
theorem p2LkMain_b_onestep_of_unif {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ)
    (hscore : ∀ ηs, M.HypC nobs ηs → UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0))
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η := by
  intro hL ηs calU _ hballs hCs ut Ihat T hut hadm hT η hCη
  obtain ⟨c, C, hc, hEig, -⟩ := hL.2.2.1
  exact htransfer η hCη T (P2Model.p2_expand_oneStep_of_unif hG hc hEig (hscore ηs hCs) (hinfo ηs hCs)
    hballs hut hadm hT)

/-- **`P2LkMain.b_onestep` holds for Gaussian models**, from three named hypotheses at every `η*` satisfying the
hypotheses of (c):

* `hscore`: the score remainder on cubes at `η*`, relative to `Zₙ(η₀)`, `Γₙ(η₀)` under `P₀`
  (`ScoreCubeGaussian M z D ηs`; paper: uniform expansion at the base point `(ϑ₀,η*)` with (c1)–(c3));
* `hinfo`: the uniform information approximation at `η*` relative to `Γₙ(η₀)` (`InfoUnif M ηs`, e.g. from
  `InfoCube`; paper: (b) at `(ϑ₀,η*)` and (c1));
* `htransfer`: (c5) from `η₀` to every `η` satisfying the hypotheses of (c), `Expand T η₀ → Expand T η` (paper:
  Le Cam's third lemma; the last component of `P2LkMain.c`).

The eigenvalue bounds of `Γₙ(η₀)` are taken from (F4) in `M.Local nobs`; convexity of `𝒰ₙ` is not needed. -/
theorem p2LkMain_b_onestep_of_gaussian {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ)
    (hscore : ∀ ηs, M.HypC nobs ηs → M.ScoreCubeGaussian z D ηs)
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η :=
  p2LkMain_b_onestep_of_unif hG nobs (fun ηs hs => (hscore ηs hs).unifScoreApprox hG) hinfo htransfer

/-! ### The Part 3 skeleton (`P3LkMain.b_unif`, `P3LkMain.b_onestep`), verbatim analogues -/

section P3Bridges

variable {q : ℕ}

/-- `ofLp (P3act A w) = A *ᵥ ofLp w`. -/
lemma ofLp_P3act (A : Matrix (Fin q) (Fin q) ℝ) (w : P3Vec q) :
    WithLp.ofLp (P3act A w) = A *ᵥ WithLp.ofLp w := by
  ext i; simp [P3act_apply, mulVec, dotProduct]

/-- Coercivity on `Fin q → ℝ` from the eigenvalue bounds `P3EigIn A c C`. -/
lemma coercive_of_P3EigIn {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (h : P3EigIn A c C) (x : Fin q → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x :=
  coercive_of_P2EigIn (A := A) (C := C) h x

/-- Diagonal entries from the eigenvalue bounds: `A a a ≤ C`. -/
lemma diag_le_of_P3EigIn {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (h : P3EigIn A c C) (a : Fin q) :
    A a a ≤ C :=
  diag_le_of_P2EigIn (c := c) h a

end P3Bridges

namespace P3Model

variable {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}

/-- **Score remainder on cubes, Gaussian form, at nuisance `η`** (Part 3; verbatim analogue of
`P2Model.ScoreCubeGaussian`): relative to `Zₙ = gScore D n`, `Γₙ = gInfo D n` (score and information at `η₀`) under
`P₀`, whitened data `z n`. -/
def ScoreCubeGaussian (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (η : P3Vec r) : Prop :=
  ∃ (σ : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ))
    (F : ∀ n, Fin q → Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ)
    (Mq : ∀ n, Fin q → Finset (Fin q) → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (c : ℕ → Fin q → Finset (Fin q) → (Fin q → ℝ) → ℝ),
    (∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ u : P3Vec q,
      M.score n u η ω = WithLp.toLp 2 (σ n (WithLp.ofLp u) (z n ω))) ∧
    (∀ n a x u, F n a ∅ x u = σ n u x a - (gScore D n x a - (gInfo D n *ᵥ u) a)) ∧
    (∀ n a x, HasMixedPartials fun S => F n a S x) ∧
    (∀ n a S, Measurable (Function.uncurry (F n a S))) ∧
    (∀ n a S v, (Mq n a S v)ᵀ = Mq n a S v) ∧
    (∀ n a S x v, F n a S x v =
      (1 / 2) * (GaussianLean.quadForm (Mq n a S v) x - (Mq n a S v).trace) + c n a S v) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ENNReal.ofReal (Real.sqrt (2 * (Mq n a S v * Mq n a S v).trace)) +
        ‖c n a S v‖ₑ) ∂cubeMeasure T) 0) atTop (𝓝 0))

/-- **Uniform information approximation at nuisance `η`** (Part 3; relative to `Γₙ = Γₙ(η₀)`). -/
def InfoUnif (η : P3Vec r) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
    |(P3norm (M.Δ n) (M.Info n u η) - M.Γn n M.η0) i j| ≤ ε

variable {M}

variable {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion under `P₀`, sup norms** (Part 3; as `P2Model.ScoreCubeGaussian.unifScoreApprox`). -/
theorem ScoreCubeGaussian.unifScoreApprox (hG : M.IsGaussian z E D) {η : P3Vec r}
    (h : M.ScoreCubeGaussian z D η) :
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  obtain ⟨σ, F, Mq, c, hσ, hrem, hF, hmeas, hM, hFeq, hlim⟩ := h
  have hU := unifScoreApprox_of_cube_gaussian (s := σ) (Z := gScore D) (Γ := gInfo D) hrem hF hmeas hM hFeq hlim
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

/-- The score at `η₀` of a Gaussian Part 3 model is `O_P(1)` under `P₀` (sup norm) when the diagonal of `Γₙ(η₀)` is
eventually bounded. -/
theorem IsGaussian.bddP_Z (hG : M.IsGaussian z E D) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ a, M.Γn n M.η0 a a ≤ C) :
    BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖WithLp.ofLp (M.Z n M.η0 ω)‖) := by
  have h := bddP_gScore D hG.D_symm (C := C) (hC.mono fun n hn a => by rw [← hG.Γ_eq]; exact hn a)
  have hP : (fun n => (M.QM M.η0).map (z n)) = fun _ => multivariateGaussian 0 1 := funext hG.law
  rw [← hP] at h
  refine (bddP_comp_of_map_law (M.QM M.η0) hG.z_meas h).of_abs_le_ae (Eventually.of_forall fun n => ?_)
  filter_upwards [hG.Z_eq n] with ω hω
  rw [hω]

/-- Version of `p3_expand_oneStep_of_gaussian` taking the uniform score expansion (`UnifScoreApprox`)
directly instead of `ScoreCubeGaussian` (any route, e.g. the first-derivative hypothesis `ScoreCubeGaussianD1` of
`MLEJets.GaussianMorrey`). -/
theorem p3_expand_oneStep_of_unif (hG : M.IsGaussian z E D) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P3EigIn (M.Γn n M.η0) c C) {ηs : P3Vec r}
    (hs : UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0))
    (hinfo : M.InfoUnif ηs) {calU : ℕ → Set (P3Vec q)}
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    {ut : ℕ → M.Ω → P3Vec q} {Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ} {T : ℕ → M.Ω → P3Vec q}
    (hut : P3OP (M.QM M.η0) ut) (hadm : M.AdmissibleI ηs ut Ihat) (hT : M.IsOneStep ηs calU ut Ihat T) :
    M.Expand T M.η0 := by
  set P : ∀ _ : ℕ, Measure M.Ω := fun _ => M.QM M.η0
  have hut2 : P2OP (M.QM M.η0) ut := hut
  have hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ M.Γn n M.η0 *ᵥ x :=
    hEig.mono fun n hn => coercive_of_P3EigIn hn
  have hZ := hG.bddP_Z (hEig.mono fun n hn a => diag_le_of_P3EigIn hn a)
  have hut' := bddP_ofLp_of_P2OP (M.QM M.η0) hut2
  have hI : ∀ i j, ConvP (Ω := fun _ => M.Ω) P
      (fun n ω => P3norm (M.Δ n) (Ihat n ω) i j - M.Γn n M.η0 i j) := by
    intro i j
    have h1 : ConvP (Ω := fun _ => M.Ω) P (fun n ω => P3norm (M.Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j) :=
      (convP_const_iff_tendstoInMeasure _ _).2 (hadm i j)
    have h2 : ConvP (Ω := fun _ => M.Ω) P
        (fun n ω => (P3norm (M.Δ n) (M.Info n (ut n ω) ηs) - M.Γn n M.η0) i j) :=
      convP_apply_of_unif (f := fun n u => (P3norm (M.Δ n) (M.Info n u ηs) - M.Γn n M.η0) i j)
        (fun T ε hε => (hinfo T ε hε).mono fun n hn u hu => hn u hu i j)
        (bddP_of_P2OP (M.QM M.η0) hut2)
    refine (h1.add h2).congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [P3norm_sub]; simp only [Matrix.sub_apply]; ring_nf
  have hU : ∀ R : ℝ, ∀ᶠ n in atTop, {u : P3Vec q | ‖u‖ ≤ R} ⊆ calU n := fun R =>
    (hballs R).mono fun n hn u hu => hn (mem_closedBall_zero_iff.2 hu)
  have hg1 := tendsto_measure_not_mem_of_bddP (P := P) hU (bddP_of_P2OP (M.QM M.η0) hut2)
  have hg2 := tendsto_measure_det_eq_zero (P := P) (Ihat := fun n ω => P3norm (M.Δ n) (Ihat n ω)) hc hcoer hI
  have hg := hg1.add hg2
  rw [add_zero] at hg
  have hT' : Tendsto (fun n => P n {ω | WithLp.ofLp (T n ω) ≠ WithLp.ofLp (ut n ω) +
      (P3norm (M.Δ n) (Ihat n ω))⁻¹ *ᵥ WithLp.ofLp (M.score n (WithLp.toLp 2 (WithLp.ofLp (ut n ω))) ηs ω)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
    obtain ⟨h1, h2⟩ := hne
    have hdet : (Ihat n ω).det ≠ 0 := by
      intro h0
      apply h2
      simp [P3norm, P3diag, Matrix.det_mul, h0]
    apply hω
    rw [hT n ω, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, hdet⟩), WithLp.ofLp_add, ofLp_P3act, WithLp.toLp_ofLp]
  have hmain := oneStep_expansion_of_eq (P := P) (T := fun n ω => WithLp.ofLp (T n ω)) hc hcoer hs hZ hut' hI hT'
  refine tendstoInMeasure_of_convP_ofLp (M.QM M.η0) (hmain.congr_abs (Eventually.of_forall fun n =>
    ae_of_all _ fun ω => ?_))
  rw [WithLp.ofLp_sub, ofLp_P3act]

/-- **`Expand T η₀` for the guarded one-step estimator** of a Gaussian Part 3 model (as
`P2Model.p2_expand_oneStep_of_gaussian`). -/
theorem p3_expand_oneStep_of_gaussian (hG : M.IsGaussian z E D) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P3EigIn (M.Γn n M.η0) c C) {ηs : P3Vec r}
    (hscore : M.ScoreCubeGaussian z D ηs) (hinfo : M.InfoUnif ηs) {calU : ℕ → Set (P3Vec q)}
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    {ut : ℕ → M.Ω → P3Vec q} {Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ} {T : ℕ → M.Ω → P3Vec q}
    (hut : P3OP (M.QM M.η0) ut) (hadm : M.AdmissibleI ηs ut Ihat) (hT : M.IsOneStep ηs calU ut Ihat T) :
    M.Expand T M.η0 :=
  p3_expand_oneStep_of_unif hG hc hEig (hscore.unifScoreApprox hG) hinfo hballs hut hadm hT

end P3Model

/-- Version of `p3LkMain_b_onestep_of_gaussian` taking the uniform score expansion (`UnifScoreApprox`)
directly instead of `ScoreCubeGaussian` (any route, e.g. the first-derivative hypothesis `ScoreCubeGaussianD1` of
`MLEJets.GaussianMorrey`). -/
theorem p3LkMain_b_onestep_of_unif {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ)
    (hscore : ∀ ηs, M.HypC nobs ηs → UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0))
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P3Vec q), P3OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η := by
  intro hL ηs calU _ hballs hCs ut Ihat T hut hadm hT η hCη
  obtain ⟨c, C, hc, hEig, -⟩ := hL.2.2.1
  exact htransfer η hCη T (P3Model.p3_expand_oneStep_of_unif hG hc hEig (hscore ηs hCs) (hinfo ηs hCs)
    hballs hut hadm hT)

/-- **`P3LkMain.b_onestep` holds for Gaussian Part 3 models**, from `hscore` (`P3Model.ScoreCubeGaussian` at every `η*`
with `HypC`), `hinfo` (`P3Model.InfoUnif` at every such `η*`) and `htransfer` (`Expand T η₀ → Expand T η` for `η` with
`HypC`), as `p2LkMain_b_onestep_of_gaussian`. -/
theorem p3LkMain_b_onestep_of_gaussian {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ)
    (hscore : ∀ ηs, M.HypC nobs ηs → M.ScoreCubeGaussian z D ηs)
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P3Vec q), P3OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η :=
  p3LkMain_b_onestep_of_unif hG nobs (fun ηs hs => (hscore ηs hs).unifScoreApprox hG) hinfo htransfer

/-! ### The tools skeleton (`Exper`): the field `LikThm.b` for the concrete one-step estimator `oneStepEst` -/

namespace LK

variable {q : ℕ} {N : Type*}

/-- **Uniform information approximation at nuisance `η*`** for an experiment (relative to `Γₙ = Γₙ(η₀)`): for every
`T` and `ε > 0`, eventually `|(Iₙ(u,η*) - Γₙ)ᵢⱼ| ≤ ε` for all `‖u‖ ≤ T` and all `i, j` (`Iₙ` the normalized
information field `Exper.I`). Paper: (b) at the base point `(ϑ₀,η*)` together with (c1). -/
def Exper.InfoUnif {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (X : Exper Ω q N) (ηs : N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ i j, |X.I n u ηs i j - X.Γ n X.η₀ i j| ≤ ε

/-- **Score remainder on cubes, Gaussian form, for an experiment at nuisance `η*`** (relative to `Zₙ = gScore Dm`,
`Γₙ = gInfo Dm`, whitened data `x ∈ ℝ^{m n}`): there are mixed partials `Fₙ,ₐ,S` (jointly measurable) of the `a`-th
coordinate of the remainder `scₙ(u,η*)(x) - (gScoreₙ(x) - gInfoₙ u)`, each of the form `½(xᵀMx - tr M) + c` with
`M = Mqₙ,ₐ,S(v)` symmetric and `c = cₙ,ₐ,S(v)` deterministic, and `∑_S ∫_{[-T,T]^S} (√(2 tr M²) + |c|)(v_S,0) dv_S → 0`
for every `a`, `T` (as `P2Model.ScoreCubeGaussian`). -/
def Exper.ScoreCubeGaussian {m : ℕ → ℕ} (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (ηs : N) : Prop :=
  ∃ (F : ∀ n, Fin q → Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ)
    (Mq : ∀ n, Fin q → Finset (Fin q) → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (c : ℕ → Fin q → Finset (Fin q) → (Fin q → ℝ) → ℝ),
    (∀ n a x u, F n a ∅ x u = X.sc n u ηs x a - (gScore Dm n x a - (gInfo Dm n *ᵥ u) a)) ∧
    (∀ n a x, HasMixedPartials fun S => F n a S x) ∧
    (∀ n a S, Measurable (Function.uncurry (F n a S))) ∧
    (∀ n a S v, (Mq n a S v)ᵀ = Mq n a S v) ∧
    (∀ n a S x v, F n a S x v =
      (1 / 2) * (GaussianLean.quadForm (Mq n a S v) x - (Mq n a S v).trace) + c n a S v) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ENNReal.ofReal (Real.sqrt (2 * (Mq n a S v * Mq n a S v).trace)) +
        ‖c n a S v‖ₑ) ∂cubeMeasure T) 0) atTop (𝓝 0))

variable {m : ℕ → ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion for Gaussian experiments from cube bounds**: if every mixed partial of every
coordinate of the remainder `scₙ(u,η*) - (gScoreₙ - gInfoₙ u)` is `½(xᵀMx - tr M) + c` (`M` symmetric) with
`∑_S ∫_{[-T,T]^S} (√(2 tr M²) + |c|) → 0`, then `UnifScoreApprox` holds under `P₀ = N(0,I)` relative to `Zₙ(η₀)`,
`Γₙ(η₀)` (`AsymptoticStats.unifScoreApprox_of_cube_gaussian`). -/
theorem unifScoreApprox_of_cube_gaussian_exper (hX : IsGaussianExper X E Dm)
    {sc : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {ηs : N}
    {F : ∀ n, Fin q → Finset (Fin q) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) → ℝ}
    (hrem : ∀ n a x u, F n a ∅ x u = sc n u ηs x a - (gScore Dm n x a - (gInfo Dm n *ᵥ u) a))
    (hF : ∀ n a x, HasMixedPartials fun S => F n a S x) (hmeas : ∀ n a S, Measurable (Function.uncurry (F n a S)))
    {Mq : ∀ n, Fin q → Finset (Fin q) → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → Fin q → Finset (Fin q) → (Fin q → ℝ) → ℝ} (hM : ∀ n a S v, (Mq n a S v)ᵀ = Mq n a S v)
    (hFeq : ∀ n a S x v, F n a S x v =
      (1 / 2) * (GaussianLean.quadForm (Mq n a S v) x - (Mq n a S v).trace) + c n a S v)
    (hlim : ∀ a (T : ℝ), Tendsto (fun n => ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∫⋯∫⁻_S, (fun v => ENNReal.ofReal (Real.sqrt (2 * (Mq n a S v * Mq n a S v).trace)) + ‖c n a S v‖ₑ)
        ∂cubeMeasure T) 0) atTop (𝓝 0)) :
    UnifScoreApprox (Pb X X.η₀) (fun n u ω => sc n u ηs ω) (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) := by
  have hZ : (fun n => X.Z n X.η₀) = gScore Dm := funext hX.Z_eq
  have hΓ : (fun n => X.Γ n X.η₀) = gInfo Dm := funext hX.Γ_eq
  rw [hX.pb_eq, hZ, hΓ]
  exact unifScoreApprox_of_cube_gaussian hrem hF hmeas hM hFeq hlim

/-- The bundled cube hypothesis `Exper.ScoreCubeGaussian` gives the uniform score expansion of the score field
`X.sc` at `η*` under `P₀` (`unifScoreApprox_of_cube_gaussian_exper`). -/
theorem Exper.ScoreCubeGaussian.unifScoreApprox (hX : IsGaussianExper X E Dm) {ηs : N}
    (h : X.ScoreCubeGaussian Dm ηs) :
    UnifScoreApprox (Pb X X.η₀) (fun n u ω => X.sc n u ηs ω) (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) := by
  obtain ⟨F, Mq, c, hrem, hF, hmeas, hM, hFeq, hlim⟩ := h
  exact unifScoreApprox_of_cube_gaussian_exper hX hrem hF hmeas hM hFeq hlim

/-- **Admissibility reduces to `Γₙ(η₀)`**: if `Î - Iₙ(T̃,η*) = o_P(1)` under `P₀` (entrywise), `T̃ = O_P(1)` and the
information field is uniformly close to `Γₙ(η₀)` on balls (`Exper.InfoUnif`), then `Î - Γₙ(η₀) = o_P(1)`. -/
theorem convP_Ihat_sub_of_infoUnif {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Y : Exper Ω q N} {ηs : N}
    (hinfo : Y.InfoUnif ηs) {T : ∀ n, Ω n → Fin q → ℝ} (hT : AsymptoticStats.BddP (Pb Y Y.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb Y Y.η₀) (fun n ω => Ihat n ω i j - Y.I n (T n ω) ηs i j)) (i j : Fin q) :
    AsymptoticStats.ConvP (Pb Y Y.η₀) (fun n ω => Ihat n ω i j - Y.Γ n Y.η₀ i j) := by
  have h2 : AsymptoticStats.ConvP (Pb Y Y.η₀) (fun n ω => Y.I n (T n ω) ηs i j - Y.Γ n Y.η₀ i j) :=
    convP_apply_of_unif (f := fun n u => Y.I n u ηs i j - Y.Γ n Y.η₀ i j)
      (fun T ε hε => (hinfo T ε hε).mono fun n hn u hu => hn u hu i j) hT
  exact ((hadm i j).add h2).congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => by ring_nf)

/-- **One-step expansion under `P₀` for a general experiment.** If `Γₙ(η₀)` has eigenvalues in `[c,C]`, `Zₙ(η₀) = O_P(1)`
under `P₀`, the score field has the uniform expansion at `η*` relative to `Zₙ(η₀)`, `Γₙ(η₀)` (`UnifScoreApprox`), the
information field is uniformly close to `Γₙ(η₀)` (`Exper.InfoUnif`), the pilot is `O_P(1)` and `Î` is admissible
(`Î - Iₙ(T̃,η*) = o_P(1)`), then `ExpandsUnder Y (oneStepEst Y.sc Î T̃ η*) η₀ η₀`
(`AsymptoticStats.oneStep_expansion`). -/
theorem expandsUnder_oneStepEst_of_unif {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Y : Exper Ω q N}
    (hEig : EigBdd (fun n => Y.Γ n Y.η₀))
    (hZ : AsymptoticStats.BddP (Pb Y Y.η₀) (fun n ω => ‖Y.Z n Y.η₀ ω‖)) {ηs : N}
    (hs : UnifScoreApprox (Pb Y Y.η₀) (fun n u ω => Y.sc n u ηs ω) (fun n => Y.Z n Y.η₀) (fun n => Y.Γ n Y.η₀))
    (hinfo : Y.InfoUnif ηs) {T : ∀ n, Ω n → Fin q → ℝ}
    (hT : AsymptoticStats.BddP (Pb Y Y.η₀) (fun n ω => ‖T n ω‖)) {Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb Y Y.η₀) (fun n ω => Ihat n ω i j - Y.I n (T n ω) ηs i j)) :
    ExpandsUnder Y (oneStepEst Y.sc Ihat T ηs) Y.η₀ Y.η₀ := by
  obtain ⟨c, C, hc, hev⟩ := hEig
  have hcoer : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Y.Γ n Y.η₀ *ᵥ x := hev.mono fun n hn x => (hn x).1
  have hI : ∀ i j, AsymptoticStats.ConvP (Pb Y Y.η₀) (fun n ω => Ihat n ω i j - Y.Γ n Y.η₀ i j) :=
    convP_Ihat_sub_of_infoUnif hinfo hT hadm
  have h := AsymptoticStats.oneStep_expansion (Ihat := Ihat) (ut := T) hc hcoer hs hZ hT hI
  exact h

/-- **One-step expansion under `P₀` for Gaussian experiments.** For a whitened Gaussian experiment with `EigBdd Γₙ(η₀)`,
the score remainder on cubes at `η*` (`Exper.ScoreCubeGaussian`), the uniform information approximation at `η*`
(`Exper.InfoUnif`), a pilot `T = O_P(1)` and an admissible `Î`: `ExpandsUnder X (oneStepEst X.sc Î T η*) η₀ η₀`. -/
theorem expandsUnder_oneStepEst_of_gaussian (hX : IsGaussianExper X E Dm) (hEig : EigBdd (fun n => X.Γ n X.η₀))
    {ηs : N} (hscore : X.ScoreCubeGaussian Dm ηs) (hinfo : X.InfoUnif ηs)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hT : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) ηs i j)) :
    ExpandsUnder X (oneStepEst X.sc Ihat T ηs) X.η₀ X.η₀ := by
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, C, hc, hev⟩ := hEig
    exact bddP_score_of_gaussian hX (hev.mono fun n hn x => (hn x).2)
  exact expandsUnder_oneStepEst_of_unif hEig hZ (hscore.unifScoreApprox hX) hinfo hT hadm

/-- **The field `LikThm.b` for Gaussian experiments.** For every `η*`, `η` satisfying `HypC`, every pilot
`T = O_P(1)` under `P₀` and every admissible `Î` (`Î - Iₙ(T,η*) = o_P(1)`),
`ExpandsUnder X (oneStepEst X.sc Î T η*) η η`. Named hypotheses (paper-side): `hscore` (score remainder on cubes at
`η*`, relative to `Zₙ(η₀)`, `Γₙ(η₀)` under `P₀`), `hinfo` (uniform information approximation at `η*`), and `htransfer`
((c5) from `η₀` to `η`: `ExpandsUnder X T η₀ η₀ → ExpandsUnder X T η η`, the first half of `LikThm.c5` with `η* = η₀`).
`EigBdd Γₙ(η₀)` is taken from (F4) in `HypC`. -/
theorem likThm_b_of_gaussian [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (R : Rep q N d)
    (hX : IsGaussianExper X E Dm)
    (hscore : ∀ ηs, HypC X R ηs → X.ScoreCubeGaussian Dm ηs) (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs)
    (htransfer : ∀ η, HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ExpandsUnder X T X.η₀ X.η₀ → ExpandsUnder X T η η) :
    ∀ ηs η : N, HypC X R ηs → HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      GaussianLean.Skeleton.LK.BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, GaussianLean.Skeleton.LK.ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) ηs i j)) →
        ExpandsUnder X (oneStepEst X.sc Ihat T ηs) η η :=
  fun ηs η hs hη _ hT _ hI =>
    htransfer η hη _ (expandsUnder_oneStepEst_of_gaussian hX hs.1.2.2.1.1 (hscore ηs hs) (hinfo ηs hs) hT hI)

end LK

end GaussianLean.Skeleton
