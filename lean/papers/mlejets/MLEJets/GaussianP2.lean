import MLEJets.Skeleton.Part2
import AsymptoticStats.GaussianLAN

/-!
# Part (a) of `thm:lk-main` (Part 2 skeleton) for Gaussian models

Bridge between the whitened Gaussian experiment of `AsymptoticStats.GaussianLAN` / `AsymptoticStats.GaussianScore` and
the Part 2 skeleton `MLEJets.Skeleton.Part2` (`P2Model`, `P2Model.LAN`, `P2LkMain.a`), mirroring
`GaussianLean.Skeleton.LK.likThm_a_of_gaussian` of `MLEJets.GaussianPartA`.

In the Part 2 skeleton all data live on one space `M.Ω` with law `M.QM η`. A model is *Gaussian* at `η₀`
(`P2Model.IsGaussian M z E D`) for a whitened data map `z n : M.Ω → ℝ^{m n}` if `(M.QM M.η0).map (z n) = N(0, I)`,
`M.L n u η₀ = gLogLik E n u ∘ z n` a.e., `M.Z n η₀ = gScore D n ∘ z n` a.e. (as a vector of `P2Vec q`),
`M.Γn n η₀ = gInfo D n`, and the `E n u`, `D n a` are symmetric.

## Main results

* `convP_comp_of_map`: `o_P(1)` under the laws `μ.map zₙ` pulls back to `o_P(1)` of `Xₙ ∘ zₙ` under `μ`
  (outer probabilities; only `AEMeasurable zₙ` is needed).
* `tendstoInDistribution_comp_of_map_eq`: convergence in distribution of `Xₙ` under `νₙ = μ.map zₙ` gives convergence
  in distribution of `Xₙ ∘ zₙ` under `μ`; `tendstoInDistribution_congr_ae`: invariance under a.e. equality.
* `P2Model.IsGaussian.lan`: under (H1) `‖E n uₙ‖ → 0`, (H2) `tr(Rₙ²) → 0` for sup-bounded `uₙ`, (H3) `tr(D_a²) ≤ C`
  and `‖D n a‖ → 0`, `M.LAN M.η0`.
* `p2LkMain_a_of_gaussian`: the conclusion `M.Local nobs → M.LAN M.η0` of the field `P2LkMain.a` (premise unused).

Matrix norms are spectral norms (`Matrix.Norms.L2Operator`).
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open scoped Matrix.Norms.L2Operator

/-! ### Transport along a measurable map -/

/-- **Pullback of `o_P(1)`**: if `Xₙ = o_P(1)` under `μ.map zₙ`, then `Xₙ ∘ zₙ = o_P(1)` under `μ`
(outer probabilities, `μ (zₙ⁻¹' A) ≤ (μ.map zₙ) A` for every set `A`). -/
theorem convP_comp_of_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {F : ℕ → Type*}
    [∀ n, MeasurableSpace (F n)] {z : ∀ n, Ω → F n} (hz : ∀ n, AEMeasurable (z n) μ) {X : ∀ n, F n → ℝ}
    (h : ConvP (fun n => μ.map (z n)) X) :
    ConvP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => X n (z n ω)) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    (fun n => Measure.le_map_apply (hz n) {x | ε ≤ |X n x|})

/-- **Convergence in distribution depends only on the laws**: if `Xₙ ⇒ Z` under `νₙ` and `νₙ = μ.map zₙ` with `zₙ`
a.e.-measurable, then `Xₙ ∘ zₙ ⇒ Z` under `μ`. -/
theorem tendstoInDistribution_comp_of_map_eq {ι : Type*} {l : Filter ι} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ι → Type*} [∀ i, MeasurableSpace (F i)]
    {ν : ∀ i, Measure (F i)} [∀ i, IsProbabilityMeasure (ν i)] {z : ∀ i, Ω → F i}
    (hz : ∀ i, AEMeasurable (z i) μ) (hmap : ∀ i, μ.map (z i) = ν i)
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, F i → E} {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → E} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] (h : TendstoInDistribution X l Z ν μ') :
    TendstoInDistribution (fun i ω => X i (z i ω)) l Z (fun _ => μ) μ' := by
  have hX : ∀ i, AEMeasurable (X i) (μ.map (z i)) := fun i => by
    rw [hmap i]; exact h.forall_aemeasurable i
  refine ⟨fun i => (hX i).comp_aemeasurable (hz i), h.aemeasurable_limit, ?_⟩
  have heq : ∀ i, (μ.map fun ω => X i (z i ω)) = (ν i).map (X i) := fun i => by
    rw [← hmap i, AEMeasurable.map_map_of_aemeasurable (hX i) (hz i)]
    rfl
  convert h.tendsto using 2 with i
  exact Subtype.ext (by simp [heq i])

/-- Convergence in distribution is invariant under a.e. equality of the random variables. -/
theorem tendstoInDistribution_congr_ae {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Y : ∀ i, Ω i → E} {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → E} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] (hXY : ∀ i, X i =ᵐ[μ i] Y i) (h : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution Y l Z μ μ' := by
  refine ⟨fun i => (h.forall_aemeasurable i).congr (hXY i), h.aemeasurable_limit, ?_⟩
  convert h.tendsto using 2 with i
  exact Subtype.ext (by simp [Measure.map_congr (hXY i)])

/-- The sup norm of the coordinates of a Euclidean vector is at most its Euclidean norm. -/
lemma norm_ofLp_le_P2Vec {q : ℕ} (u : P2Vec q) : ‖WithLp.ofLp u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => by simpa using PiLp.norm_apply_le u i

/-! ### Gaussian models -/

/-- A Part 2 model is a **whitened Gaussian model at `η₀`** with whitened data `z n : M.Ω → ℝ^{m n}`, perturbations `E`
and derivative matrices `D`: under `M.QM M.η0` the law of `z n` is `N(0, I)`, the log-likelihood ratio `M.L n u M.η0`
is a.e. `gLogLik E n u ∘ z n`, the normalized score `M.Z n M.η0` is a.e. `gScore D n ∘ z n`, the normalized
information is `M.Γn n M.η0 = gInfo D n`, and `E n u`, `D n a` are symmetric.  (The whitened data are assumed, not
constructed from `M.data`; `m` is arbitrary, typically `M.N`.) -/
structure P2Model.IsGaussian {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- the whitened data are a.e.-measurable -/
  z_meas : ∀ n, AEMeasurable (z n) (M.QM M.η0)
  /-- the law of the whitened data is `N(0, I)` -/
  law : ∀ n, (M.QM M.η0).map (z n) = multivariateGaussian 0 1
  /-- the log-likelihood ratio is `gLogLik E` of the whitened data -/
  L_eq : ∀ n (u : P2Vec q), ∀ᵐ ω ∂M.QM M.η0, M.L n u M.η0 ω = gLogLik E n (WithLp.ofLp u) (z n ω)
  /-- the normalized score is `gScore D` of the whitened data -/
  Z_eq : ∀ n, M.Z n M.η0 =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2 (gScore D n (z n ω))
  /-- the normalized information is `gInfo D` -/
  Γ_eq : ∀ n, M.Γn n M.η0 = gInfo D n
  /-- the perturbations are symmetric -/
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  /-- the derivative matrices are symmetric -/
  D_symm : ∀ n a, (D n a)ᵀ = D n a

namespace P2Model.IsGaussian

variable {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The inner product with the score and the quadratic form in `P2Vec q` are the dot products of
`AsymptoticStats.GaussianLAN`. -/
lemma inner_sub_P2qf (u : P2Vec q) (n : ℕ) (x : EuclideanSpace ℝ (Fin (m n))) :
    inner ℝ u (WithLp.toLp 2 (gScore D n x)) - 1 / 2 * P2qf (gInfo D n) u =
      WithLp.ofLp u ⬝ᵥ gScore D n x - (WithLp.ofLp u ⬝ᵥ (gInfo D n *ᵥ WithLp.ofLp u)) / 2 := by
  simp only [PiLp.inner_apply, P2qf, dotProduct, RCLike.inner_apply, conj_trivial]
  ring_nf
  simp [mul_comm]
  ring

/-- **LAN expansion part**: for every bounded `uₙ` in `P2Vec q`, under (H1)–(H3),
`Lₙ(uₙ) - Lₙ(0) - (⟨uₙ, Zₙ⟩ - ½ uₙᵀΓₙuₙ) → 0` in `M.QM M.η0`-measure. -/
theorem lan_expansion (hG : M.IsGaussian z E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (u : ℕ → P2Vec q) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    TendstoInMeasure (M.QM M.η0)
      (fun n ω => M.L n (u n) M.η0 ω - M.L n 0 M.η0 ω -
        (inner ℝ (u n) (M.Z n M.η0 ω) - (1 / 2) * P2qf (M.Γn n M.η0) (u n))) atTop 0 := by
  obtain ⟨T, hT⟩ := hu
  set v : ℕ → Fin q → ℝ := fun n => WithLp.ofLp (u n) with hv
  have hvT : ∃ T, ∀ n, ‖v n‖ ≤ T := ⟨T, fun n => (norm_ofLp_le_P2Vec (u n)).trans (hT n)⟩
  have hconv := convP_gLogLik_sub hG.D_symm hG.E_symm hvT (h1 v hvT) (h2 v hvT) hC
  have hP : (fun n => (M.QM M.η0).map (z n)) = fun n => multivariateGaussian 0 1 := funext hG.law
  rw [← hP] at hconv
  have hpull := convP_comp_of_map (M.QM M.η0) hG.z_meas hconv
  have hfin := hpull.congr_abs (X := fun n ω => M.L n (u n) M.η0 ω - M.L n 0 M.η0 ω -
        (inner ℝ (u n) (M.Z n M.η0 ω) - (1 / 2) * P2qf (M.Γn n M.η0) (u n))) <|
    Eventually.of_forall fun n => by
      filter_upwards [hG.L_eq n (u n), hG.Z_eq n] with ω hL hZ
      rw [hL, hZ, M.L_base, hG.Γ_eq, inner_sub_P2qf, sub_zero]
  exact (convP_const_iff_tendstoInMeasure _ _).1 hfin

/-- **Score CLT part**: along every strictly monotone `φ` with `Γ_{φ n} → Γ`, `Z_{φ n} ⇒ N(0, Γ)` under `M.QM M.η0`,
under (H3) and `‖D n a‖ → 0`. -/
theorem lan_score (hG : M.IsGaussian z E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hφ : StrictMono φ) (hΓ : Tendsto (fun n => M.Γn (φ n) M.η0) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun n => M.Z (φ n) M.η0) atTop id (fun _ => M.QM M.η0)
      (multivariateGaussian 0 Γ) := by
  have hΓ' : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ) := by
    simpa only [hG.Γ_eq] using hΓ
  have h := tendstoInDistribution_gScore_comp D hG.D_symm hnorm hC hφ hΓ' (HasLaw.id (μ := multivariateGaussian 0 Γ))
  have h' := tendstoInDistribution_comp_of_map_eq (μ := M.QM M.η0) (z := fun k => z (φ k))
    (fun k => hG.z_meas (φ k)) (fun k => hG.law (φ k)) h
  exact tendstoInDistribution_congr_ae (fun k => (hG.Z_eq (φ k)).symm) h'

/-- **LAN at `η₀`** for a Gaussian Part 2 model, under (H1) `‖E n uₙ‖ → 0`, (H2) `tr(Rₙ²) → 0` (for every sup-bounded
`uₙ : Fin q → ℝ`), (H3) `tr(D_a²) ≤ C` and `‖D n a‖ → 0`. -/
theorem lan (hG : M.IsGaussian z E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) : M.LAN M.η0 :=
  ⟨fun u hu => hG.lan_expansion h1 h2 hC u hu, fun φ Γ hφ hΓ => hG.lan_score hC hnorm φ Γ hφ hΓ⟩

end P2Model.IsGaussian

/-- **`P2LkMain.a` holds for Gaussian models**: if `M` is a whitened Gaussian model at `η₀` satisfying (H1)–(H3) and
`‖D n a‖ → 0`, then `M.Local nobs → M.LAN M.η0` for every `nobs` (the premise is not used). -/
theorem p2LkMain_a_of_gaussian {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    M.Local nobs → M.LAN M.η0 :=
  fun _ => hG.lan h1 h2 hC hnorm

end GaussianLean.Skeleton
