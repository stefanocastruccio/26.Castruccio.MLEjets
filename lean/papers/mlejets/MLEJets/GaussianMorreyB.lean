import MLEJets.GaussianB
import AsymptoticStats.Morrey

/-!
# Score remainder of (b) in first-derivative form (Morrey route)

Split from `MLEJets.GaussianMorrey` (so that `Bridge/ComposeP2`, `Bridge/ComposeP3` can use it without importing the
`Exper`-level (d) chain). First-derivative versions of the named hypotheses `LK.Exper.ScoreCubeGaussian`,
`P2Model.ScoreCubeGaussian`, `P3Model.ScoreCubeGaussian`, following the paper's `lem:lk-sup` (Morrey's inequality,
`AsymptoticStats.Morrey`):

* `LK.Exper.ScoreCubeGaussianD1`, `LK.Exper.ScoreCubeGaussianD1.unifScoreApprox` (as
  `LK.Exper.ScoreCubeGaussian.unifScoreApprox`).
* `P2Model.ScoreCubeGaussianD1`, `P3Model.ScoreCubeGaussianD1` with `.unifScoreApprox`, and
  `p2LkMain_b_onestep_of_gaussian_D1`, `p3LkMain_b_onestep_of_gaussian_D1` (as `p2LkMain_b_onestep_of_gaussian`,
  `p3LkMain_b_onestep_of_gaussian`, through the `…_of_unif` versions in `MLEJets.GaussianB`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}

/-- **Score remainder, first-derivative Gaussian form, for an experiment at nuisance `η*`** (relative to
`Zₙ = gScore Dm`, `Γₙ = gInfo Dm`, whitened data `x`): every coordinate of the remainder is
`scₙ(u,η*)(x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙ u)ₐ) = ½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` with continuous first partials
`Mq'ₙ,ₐ,ₖ`, `c'ₙ,ₐ,ₖ` in `u` (`HasFirstPartials`, entrywise), symmetric matrices, and for one `s > max 1 q` and every
`a`, `T`: `∫_{[-T,T]^q} ((2 tr Mq²)^{s/2} + |c|^s) → 0`, `∫_{[-T,T]^q} ∑ₖ ((2 tr Mq'ₖ²)^{s/2} + |c'ₖ|^s) → 0`. -/
def Exper.ScoreCubeGaussianD1 (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N)
    (Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (ηs : N) (s : ℝ) : Prop :=
  ∃ (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → Fin q → (Fin q → ℝ) → ℝ),
    (∀ n a x u, X.sc n u ηs x a - (gScore Dm n x a - (gInfo Dm n *ᵥ u) a) =
      (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ n a i j, HasFirstPartials (fun u => Mq n a u i j) (fun k u => Mq' n a k u i j)) ∧
    (∀ n a, HasFirstPartials (c n a) (c' n a)) ∧
    (∀ n a u, (Mq n a u)ᵀ = Mq n a u) ∧ (∀ n a k u, (Mq' n a k u)ᵀ = Mq' n a k u) ∧
    1 < s ∧ (q : ℝ) < s ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Set.Icc (-T) T,
      chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0)) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Set.Icc (-T) T,
      ∑ k, chaosMom s (Mq' n a k u) (c' n a k u)) atTop (𝓝 0))

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The first-derivative score hypothesis gives the uniform score expansion of `X.sc` at `η*` under `P₀`
(`AsymptoticStats.unifScoreApprox_of_cube_gaussian_morrey`; same conclusion as
`Exper.ScoreCubeGaussian.unifScoreApprox`). -/
theorem Exper.ScoreCubeGaussianD1.unifScoreApprox (hX : IsGaussianExper X E Dm) {ηs : N} {s : ℝ}
    (h : X.ScoreCubeGaussianD1 Dm ηs s) :
    UnifScoreApprox (Pb X X.η₀) (fun n u ω => X.sc n u ηs ω) (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) := by
  obtain ⟨Mq, Mq', c, c', hrem, hM, hc, hMs, hM's, hs1, hsq, hl0, hl1⟩ := h
  have hZ : (fun n => X.Z n X.η₀) = gScore Dm := funext hX.Z_eq
  have hΓ : (fun n => X.Γ n X.η₀) = gInfo Dm := funext hX.Γ_eq
  rw [hX.pb_eq, hZ, hΓ]
  exact unifScoreApprox_of_cube_gaussian_morrey (sc := fun n u x => X.sc n u ηs x) hM hc hMs hM's hrem hs1 hsq
    hl0 hl1

end GaussianLean.Skeleton.LK

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats

namespace P2Model

variable {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}

/-- **Score remainder, first-derivative Gaussian form, at nuisance `η`** (replaces `P2Model.ScoreCubeGaussian`):
the normalized score at `(u, η)` is `σₙ(u, z n)` (a.e., simultaneously for all `u`), and every coordinate of the
remainder is `σₙ(u,x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙ u)ₐ) = ½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` with continuous first
partials in `u`, symmetric matrices, and `s`-th moment integrals (field and first partials) on cubes tending to `0`
for one `s > max 1 q`. -/
def ScoreCubeGaussianD1 (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (η : P2Vec r) (s : ℝ) : Prop :=
  ∃ (σ : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ))
    (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → Fin q → (Fin q → ℝ) → ℝ),
    (∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ u : P2Vec q,
      M.score n u η ω = WithLp.toLp 2 (σ n (WithLp.ofLp u) (z n ω))) ∧
    (∀ n a x u, σ n u x a - (gScore D n x a - (gInfo D n *ᵥ u) a) =
      (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ n a i j, HasFirstPartials (fun u => Mq n a u i j) (fun k u => Mq' n a k u i j)) ∧
    (∀ n a, HasFirstPartials (c n a) (c' n a)) ∧
    (∀ n a u, (Mq n a u)ᵀ = Mq n a u) ∧ (∀ n a k u, (Mq' n a k u)ᵀ = Mq' n a k u) ∧
    1 < s ∧ (q : ℝ) < s ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Set.Icc (-T) T,
      chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0)) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Set.Icc (-T) T,
      ∑ k, chaosMom s (Mq' n a k u) (c' n a k u)) atTop (𝓝 0))

variable {M} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion under `P₀`, sup norms, from the first-derivative hypothesis** (same conclusion as
`P2Model.ScoreCubeGaussian.unifScoreApprox`; `AsymptoticStats.unifScoreApprox_of_cube_gaussian_morrey`). -/
theorem ScoreCubeGaussianD1.unifScoreApprox (hG : M.IsGaussian z E D) {η : P2Vec r} {s : ℝ}
    (h : M.ScoreCubeGaussianD1 z D η s) :
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  obtain ⟨σ, Mq, Mq', c, c', hσ, hrem, hM, hc, hMs, hM's, hs1, hsq, hl0, hl1⟩ := h
  have hU := unifScoreApprox_of_cube_gaussian_morrey (sc := σ) (Z := gScore D) (Γ := gInfo D) hM hc hMs hM's
    hrem hs1 hsq hl0 hl1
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

/-- **`P2LkMain.b_onestep` for Gaussian models from the first-derivative score hypothesis** (replaces
`p2LkMain_b_onestep_of_gaussian`; via `p2LkMain_b_onestep_of_unif`). -/
theorem p2LkMain_b_onestep_of_gaussian_D1 {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ) {s : ℝ}
    (hscore : ∀ ηs, M.HypC nobs ηs → M.ScoreCubeGaussianD1 z D ηs s)
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η :=
  p2LkMain_b_onestep_of_unif hG nobs (fun ηs hs => (hscore ηs hs).unifScoreApprox hG) hinfo htransfer

namespace P3Model

variable {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}

/-- **Score remainder, first-derivative Gaussian form, at nuisance `η`** (replaces `P3Model.ScoreCubeGaussian`):
the normalized score at `(u, η)` is `σₙ(u, z n)` (a.e., simultaneously for all `u`), and every coordinate of the
remainder is `σₙ(u,x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙ u)ₐ) = ½(xᵀMqₙ,ₐ(u)x - tr Mqₙ,ₐ(u)) + cₙ,ₐ(u)` with continuous first
partials in `u`, symmetric matrices, and `s`-th moment integrals (field and first partials) on cubes tending to `0`
for one `s > max 1 q`. -/
def ScoreCubeGaussianD1 (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (η : P3Vec r) (s : ℝ) : Prop :=
  ∃ (σ : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ))
    (Mq : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Mq' : ∀ n, Fin q → Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (c : ℕ → Fin q → (Fin q → ℝ) → ℝ) (c' : ℕ → Fin q → Fin q → (Fin q → ℝ) → ℝ),
    (∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ u : P3Vec q,
      M.score n u η ω = WithLp.toLp 2 (σ n (WithLp.ofLp u) (z n ω))) ∧
    (∀ n a x u, σ n u x a - (gScore D n x a - (gInfo D n *ᵥ u) a) =
      (1 / 2) * (GaussianLean.quadForm (Mq n a u) x - (Mq n a u).trace) + c n a u) ∧
    (∀ n a i j, HasFirstPartials (fun u => Mq n a u i j) (fun k u => Mq' n a k u i j)) ∧
    (∀ n a, HasFirstPartials (c n a) (c' n a)) ∧
    (∀ n a u, (Mq n a u)ᵀ = Mq n a u) ∧ (∀ n a k u, (Mq' n a k u)ᵀ = Mq' n a k u) ∧
    1 < s ∧ (q : ℝ) < s ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Set.Icc (-T) T,
      chaosMom s (Mq n a u) (c n a u)) atTop (𝓝 0)) ∧
    (∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Set.Icc (-T) T,
      ∑ k, chaosMom s (Mq' n a k u) (c' n a k u)) atTop (𝓝 0))

variable {M} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Uniform score expansion under `P₀`, sup norms, from the first-derivative hypothesis** (same conclusion as
`P3Model.ScoreCubeGaussian.unifScoreApprox`; `AsymptoticStats.unifScoreApprox_of_cube_gaussian_morrey`). -/
theorem ScoreCubeGaussianD1.unifScoreApprox (hG : M.IsGaussian z E D) {η : P3Vec r} {s : ℝ}
    (h : M.ScoreCubeGaussianD1 z D η s) :
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) η ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  obtain ⟨σ, Mq, Mq', c, c', hσ, hrem, hM, hc, hMs, hM's, hs1, hsq, hl0, hl1⟩ := h
  have hU := unifScoreApprox_of_cube_gaussian_morrey (sc := σ) (Z := gScore D) (Γ := gInfo D) hM hc hMs hM's
    hrem hs1 hsq hl0 hl1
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

/-- **`P3LkMain.b_onestep` for Gaussian models from the first-derivative score hypothesis** (replaces
`p3LkMain_b_onestep_of_gaussian`; via `p3LkMain_b_onestep_of_unif`). -/
theorem p3LkMain_b_onestep_of_gaussian_D1 {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (nobs : ℕ → ℝ) {s : ℝ}
    (hscore : ∀ ηs, M.HypC nobs ηs → M.ScoreCubeGaussianD1 z D ηs s)
    (hinfo : ∀ ηs, M.HypC nobs ηs → M.InfoUnif ηs)
    (htransfer : ∀ η, M.HypC nobs η → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T M.η0 → M.Expand T η) :
    M.Local nobs → ∀ (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
      M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
        (T : ℕ → M.Ω → P3Vec q), P3OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
        M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η :=
  p3LkMain_b_onestep_of_unif hG nobs (fun ηs hs => (hscore ηs hs).unifScoreApprox hG) hinfo htransfer

end GaussianLean.Skeleton
