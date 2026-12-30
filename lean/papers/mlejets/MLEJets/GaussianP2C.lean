import MLEJets.GaussianP2
import MLEJets.GaussianPartC5

/-!
# Part (c) of `thm:lk-main` (Part 2 skeleton) for Gaussian models

Bridge between the Gaussian results of `AsymptoticStats` and the field `P2LkMain.c` of the Part 2 skeleton
`MLEJets.Skeleton.Part2`, mirroring `likThm_c1/c2/c4/c5_of_gaussian` (`MLEJets.GaussianPartC`, `MLEJets.GaussianPartC5`)
for the experiments `Exper` of `MLEJets.Skeleton.Tools`, and `p2LkMain_a_of_gaussian` (`MLEJets.GaussianP2`).

In the Part 2 skeleton all data live on one space `M.Ω`, with law `M.QM η` at `(ϑ₀, η)`. The model is whitened Gaussian
at `η₀` (`P2Model.IsGaussian M z E D`: `z n` has law `N(0, I)` under `M.QM M.η0`). It is *Gaussian at `η`*
(`P2Model.IsGaussianAt M z η W E' D'`) if, under `M.QM η`, the same data `z n` have law `N(0, WₙWₙᵀ)` (`Wₙ` invertible),
so that `Wₙ⁻¹zₙ` is the whitened data at `η`, and, `M.QM η`-a.e., `L(u,η) - L(0,η) = gLogLik E' ∘ Wₙ⁻¹zₙ`,
`Zₙ(η) = gScore D' ∘ Wₙ⁻¹zₙ`, and `Γₙ(η) = gInfo D'`. (The skeleton's `L` is relative to the truth `P_{0,η₀}`; only the
rebased `L(u,η) - L(0,η)` enters, which is all that `P2Model.LAN` uses.)

## Generic lemmas

* `tendstoInMeasure_zero_iff_convP_norm`: `fₙ → 0` in `μ`-measure iff `‖fₙ‖ = o_P(1)` under `μ` (`ConvP`);
* `contig_const_of_absolutelyContinuous`: `ν ≪ μ` (finite) gives `Contig (fun _ => μ) (fun _ => ν)`;
* `P2qf_eq_inner`, `P2_inv_bound`: `uᵀAu = ⟨u, Au⟩`; `P2EigIn A c C`, `c > 0`, gives `‖A⁻¹v‖ ≤ c⁻¹‖v‖`;
* `norm_toLp_le`: `‖toLp 2 x‖ ≤ K ‖x‖` (Euclidean vs sup norm on `Fin q → ℝ`);
* `P2Model.expand_transfer`: `Expand T ηs → Expand T η` if `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}` on `M.Ω`, `Zₙ(ηs) - Zₙ(η₀) → 0`
  under `P_{ϑ₀,ηs}`, `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`, and `‖Γₙ(η₀)⁻¹v‖ ≤ K‖v‖` eventually.

## Gaussian models at a general base point

* `P2Model.IsGaussianAt`, `P2Model.IsGaussian.isGaussianAt` (`W = 1` at `η₀`);
* `P2Model.IsGaussianAt.white_law`: `Wₙ⁻¹zₙ` has law `N(0, I)` under `M.QM η`;
* `P2Model.IsGaussianAt.lan`: `M.LAN η` under (H1)–(H3) for `E'`, `D'` and `‖D'ₙₐ‖ → 0`;
* `convP_norm_gScore_sub`: `‖gScore D'(W⁻¹y) - gScore D y‖ = o_P(1)` under `N(0, I)`;
* `P2Model.IsGaussianAt.tendsto_Γn_sub` (c1), `.tendstoInMeasure_score_sub_base` (c2), `.p2MutContig` (c3),
  `.tendstoInMeasure_score_sub` (c5).

## The field `P2LkMain.c`

* `P2Model.GaussianCAt`: the bundle of conditions at `η`;
* `p2LkMain_c_of_gaussian`: all six conjuncts of `P2LkMain.c` at every `η` with `M.HypC nobs η`, if the conditions
  `GaussianCAt` hold at every such `η` and `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}` (laws on `M.Ω`) for any two such points (needed
  only for the sixth conjunct, the transfer of `Expand`, since an arbitrary `Tₙ` on `M.Ω` need not be a function of
  the data; `contig_const_of_absolutelyContinuous` gives it from `M.QM η ≪ M.QM ηs`).

Matrix norms are spectral norms (`Matrix.Norms.L2Operator`).
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open scoped Matrix.Norms.L2Operator

/-! ### Generic lemmas -/

/-- Convergence in measure to `0` of vector-valued functions is `o_P(1)` of their norms. -/
theorem tendstoInMeasure_zero_iff_convP_norm {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    (μ : Measure α) (f : ℕ → α → E) :
    TendstoInMeasure μ f atTop 0 ↔ ConvP (Ω := fun _ => α) (fun _ => μ) (fun n ω => ‖f n ω‖) := by
  rw [tendstoInMeasure_iff_norm]
  simp only [ConvP, Pi.zero_apply, sub_zero, abs_norm]

/-- **Absolute continuity gives contiguity of constant sequences**: if `ν ≪ μ` (finite measures), then
`μ(Aₙ) → 0` implies `ν(Aₙ) → 0` for all sets `Aₙ` (write `ν(A) = ∫_A dν/dμ dμ`). -/
theorem contig_const_of_absolutelyContinuous {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≪ μ) :
    Contig (Ω := fun _ => α) (fun _ => μ) (fun _ => ν) := by
  intro A hA
  have := tendsto_setLIntegral_zero (μ := μ) (f := ν.rnDeriv μ) (Measure.lintegral_rnDeriv_lt_top ν μ).ne
    (s := A) hA
  simpa only [Measure.setLIntegral_rnDeriv h] using this

/-- The quadratic form is the inner product: `uᵀAu = ⟨u, Au⟩`. -/
lemma P2qf_eq_inner {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (x : P2Vec q) :
    P2qf A x = inner ℝ x (P2act A x) := by
  simp [P2qf, P2act_apply, PiLp.inner_apply, dotProduct, mulVec, mul_comm]

/-- **Bound on the inverse**: if the eigenvalues of `A` lie in `[c, C]` with `c > 0` (`P2EigIn`), then `A` is invertible
and `‖A⁻¹v‖ ≤ c⁻¹‖v‖`. -/
theorem P2_inv_bound {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (hc : 0 < c) (h : P2EigIn A c C)
    (v : P2Vec q) : ‖P2act A⁻¹ v‖ ≤ c⁻¹ * ‖v‖ := by
  have key : ∀ x : P2Vec q, c * ‖x‖ ≤ ‖P2act A x‖ := by
    intro x
    have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖P2act A x‖ :=
      (h x).1.trans ((P2qf_eq_inner A x).le.trans (real_inner_le_norm _ _))
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have : ‖x‖ * (c * ‖x‖) ≤ ‖x‖ * ‖P2act A x‖ := by nlinarith
      exact le_of_mul_le_mul_left this hpos
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : P2act A (WithLp.toLp 2 (x - y)) = 0 := by
      rw [P2act_apply]
      ext i
      have := congrFun hxy i
      simp only [mulVec, dotProduct] at this
      simp [mul_sub, Finset.sum_sub_distrib, this]
    have := key (WithLp.toLp 2 (x - y))
    rw [h0, norm_zero] at this
    have hn : ‖WithLp.toLp 2 (x - y)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (x - y))])
      (norm_nonneg _)
    have := congrArg WithLp.ofLp (norm_eq_zero.1 hn)
    simpa [sub_eq_zero] using this
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hv : P2act A (P2act A⁻¹ v) = v := by
    unfold P2act
    rw [toEuclideanCLM_toEuclideanCLM, mul_nonsing_inv _ hdet, map_one]; rfl
  have := key (P2act A⁻¹ v)
  rw [hv] at this
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact this

/-- The Euclidean norm is bounded by a multiple of the sup norm: `‖toLp 2 x‖ ≤ K ‖x‖` with `K = √q`. -/
lemma norm_toLp_le (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin q → ℝ, ‖WithLp.toLp 2 x‖ ≤ K * ‖x‖ := by
  refine ⟨((Fintype.card (Fin q) : NNReal) ^ (1 / (2 : ENNReal)).toReal : NNReal), NNReal.coe_nonneg _,
    fun x => ?_⟩
  have := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin q => ℝ)).dist_le_mul x 0
  simpa [dist_zero_right] using this

/-- **Transfer of an efficient expansion between base points** (no Gaussianity): if `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}` (laws on
`M.Ω`), `Zₙ(ηs) - Zₙ(η₀) → 0` under `P_{ϑ₀,ηs}`, `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`, and
`‖Γₙ(η₀)⁻¹v‖ ≤ K‖v‖` eventually (`K ≥ 0`), then `Expand T ηs → Expand T η`. -/
theorem P2Model.expand_transfer {q r : ℕ} (M : P2Model q r) {ηs η : P2Vec r}
    (hc : Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η))
    (hZs : TendstoInMeasure (M.QM ηs) (fun n ω => M.Z n ηs ω - M.Z n M.η0 ω) atTop 0)
    (hZ : TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ᶠ n in atTop, ∀ v : P2Vec q, ‖P2act (M.Γn n M.η0)⁻¹ v‖ ≤ K * ‖v‖)
    {T : ℕ → M.Ω → P2Vec q} (hT : M.Expand T ηs) : M.Expand T η := by
  unfold P2Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT hZs hZ ⊢
  have h1 := hT.of_contig hc
  have h2 := hZs.of_contig hc
  have hsum := (h1.add (h2.const_mul K)).add (hZ.const_mul K)
  refine hsum.of_abs_le_ae (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n η ω) =
      (T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n ηs ω)) +
        P2act (M.Γn n M.η0)⁻¹ ((M.Z n ηs ω - M.Z n M.η0 ω) - (M.Z n η ω - M.Z n M.η0 ω)) := by
    rw [map_sub, map_sub, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 := hn ((M.Z n ηs ω - M.Z n M.η0 ω) - (M.Z n η ω - M.Z n M.η0 ω))
  have h4 := norm_sub_le (M.Z n ηs ω - M.Z n M.η0 ω) (M.Z n η ω - M.Z n M.η0 ω)
  nlinarith

/-! ### Gaussian models at a general base point -/

/-- A Part 2 model is **Gaussian at the base point `(ϑ₀, η)`** relative to the data `z n : M.Ω → ℝ^{m n}` (the data
whitened at `η₀`), with invertible matrices `Wₙ`, perturbations `E` and derivative matrices `D`: under `M.QM η` the
law of `z n` is `N(0, WₙWₙᵀ)` (so `Wₙ⁻¹zₙ` is the data whitened at `η`), `M.QM η`-a.e.
`L(u,η) - L(0,η) = gLogLik E n u ∘ Wₙ⁻¹zₙ` (the skeleton's `L` is relative to the truth, hence the rebasing),
`Zₙ(η) = gScore D n ∘ Wₙ⁻¹zₙ`, `Γₙ(η) = gInfo D n`, and `E n u`, `D n a` are symmetric. -/
structure P2Model.IsGaussianAt {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))) (η : P2Vec r)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- the matrices `Wₙ` are invertible -/
  W_det : ∀ n, IsUnit (W n).det
  /-- the data are a.e.-measurable under `M.QM η` -/
  z_meas : ∀ n, AEMeasurable (z n) (M.QM η)
  /-- the law of the data under `M.QM η` is `N(0, WₙWₙᵀ)` -/
  law : ∀ n, (M.QM η).map (z n) = multivariateGaussian 0 (W n * (W n)ᵀ)
  /-- the rebased log-likelihood ratio is `gLogLik E` of the data whitened at `η` -/
  L_eq : ∀ n (u : P2Vec q), ∀ᵐ ω ∂M.QM η,
    M.L n u η ω - M.L n 0 η ω = gLogLik E n (WithLp.ofLp u) (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω))
  /-- the normalized score is `gScore D` of the data whitened at `η` -/
  Z_eq : ∀ n, M.Z n η =ᵐ[M.QM η]
    fun ω => WithLp.toLp 2 (gScore D n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)))
  /-- the normalized information is `gInfo D` -/
  Γ_eq : ∀ n, M.Γn n η = gInfo D n
  /-- the perturbations are symmetric -/
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  /-- the derivative matrices are symmetric -/
  D_symm : ∀ n a, (D n a)ᵀ = D n a

/-- A whitened Gaussian model at `η₀` (`P2Model.IsGaussian`) is Gaussian at `η₀` with `Wₙ = 1`. -/
theorem P2Model.IsGaussian.isGaussianAt {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) : M.IsGaussianAt z M.η0 (fun _ => 1) E D where
  W_det n := by simp
  z_meas := hG.z_meas
  law n := by rw [hG.law]; simp
  L_eq n u := by
    filter_upwards [hG.L_eq n u] with ω h
    rw [M.L_base, sub_zero, h, inv_one, map_one]; rfl
  Z_eq n := by
    filter_upwards [hG.Z_eq n] with ω h
    rw [h, inv_one, map_one]; rfl
  Γ_eq := hG.Γ_eq
  E_symm := hG.E_symm
  D_symm := hG.D_symm

namespace P2Model.IsGaussianAt

variable {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))} {η : P2Vec r}
  {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The law of the data under `M.QM η` is the image of `N(0, I)` under `Wₙ`. -/
lemma law_map (hY : M.IsGaussianAt z η W E D) (n : ℕ) :
    (M.QM η).map (z n) = (multivariateGaussian 0 1).map (toEuclideanCLM (𝕜 := ℝ) (W n)) := by
  rw [hY.law, map_multivariateGaussian _ _ PosSemidef.one, Matrix.mul_one]

/-- The data whitened at `η` are a.e.-measurable. -/
lemma white_meas (hY : M.IsGaussianAt z η W E D) (n : ℕ) :
    AEMeasurable (fun ω => toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)) (M.QM η) :=
  (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹).continuous.measurable.comp_aemeasurable (hY.z_meas n)

/-- **The data whitened at `η` are standard Gaussian**: `Wₙ⁻¹zₙ` has law `N(0, I)` under `M.QM η`. -/
lemma white_law (hY : M.IsGaussianAt z η W E D) (n : ℕ) :
    (M.QM η).map (fun ω => toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)) = multivariateGaussian 0 1 := by
  have hm : AEMeasurable (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹) ((M.QM η).map (z n)) :=
    (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹).continuous.measurable.aemeasurable
  have e := AEMeasurable.map_map_of_aemeasurable hm (hY.z_meas n)
  rw [Function.comp_def] at e
  rw [← e, hY.law_map, Measure.map_map (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹).continuous.measurable
    (toEuclideanCLM (𝕜 := ℝ) (W n)).continuous.measurable]
  have hid : (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ ∘ toEuclideanCLM (𝕜 := ℝ) (W n)) = id := by
    funext y
    exact (euclideanMEquiv (W n) (hY.W_det n)).symm_apply_apply y
  rw [hid, Measure.map_id]

/-- **LAN expansion part at `η`**: for every bounded `uₙ`, under (H1)–(H3) for `E`, `D`,
`Lₙ(uₙ,η) - Lₙ(0,η) - (⟨uₙ, Zₙ(η)⟩ - ½ uₙᵀΓₙ(η)uₙ) → 0` in `M.QM η`-measure. -/
theorem lan_expansion (hY : M.IsGaussianAt z η W E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (u : ℕ → P2Vec q) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    TendstoInMeasure (M.QM η)
      (fun n ω => M.L n (u n) η ω - M.L n 0 η ω -
        (inner ℝ (u n) (M.Z n η ω) - (1 / 2) * P2qf (M.Γn n η) (u n))) atTop 0 := by
  obtain ⟨T, hT⟩ := hu
  set v : ℕ → Fin q → ℝ := fun n => WithLp.ofLp (u n) with hv
  have hvT : ∃ T, ∀ n, ‖v n‖ ≤ T := ⟨T, fun n => (norm_ofLp_le_P2Vec (u n)).trans (hT n)⟩
  have hconv := convP_gLogLik_sub hY.D_symm hY.E_symm hvT (h1 v hvT) (h2 v hvT) hC
  have hP : (fun _ : ℕ => (multivariateGaussian 0 1 : Measure (EuclideanSpace ℝ (Fin _)))) =
      fun n => (M.QM η).map (fun ω => toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)) :=
    funext fun n => (hY.white_law n).symm
  rw [hP] at hconv
  have hpull := convP_comp_of_map (M.QM η) hY.white_meas hconv
  have hfin := hpull.congr_abs (X := fun n ω => M.L n (u n) η ω - M.L n 0 η ω -
        (inner ℝ (u n) (M.Z n η ω) - (1 / 2) * P2qf (M.Γn n η) (u n))) <|
    Eventually.of_forall fun n => by
      filter_upwards [hY.L_eq n (u n), hY.Z_eq n] with ω hL hZ
      rw [hL, hZ, hY.Γ_eq, P2Model.IsGaussian.inner_sub_P2qf]
  exact (convP_const_iff_tendstoInMeasure _ _).1 hfin

/-- **Score CLT part at `η`**: along every strictly monotone `φ` with `Γ_{φ n}(η) → Γ`, `Z_{φ n}(η) ⇒ N(0, Γ)` under
`M.QM η`, if `tr(D_a²) ≤ C` and `‖D n a‖ → 0`. -/
theorem lan_score (hY : M.IsGaussianAt z η W E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hφ : StrictMono φ) (hΓ : Tendsto (fun n => M.Γn (φ n) η) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun n => M.Z (φ n) η) atTop id (fun _ => M.QM η)
      (multivariateGaussian 0 Γ) := by
  have hΓ' : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ) := by
    simpa only [hY.Γ_eq] using hΓ
  have h := tendstoInDistribution_gScore_comp D hY.D_symm hnorm hC hφ hΓ'
    (HasLaw.id (μ := multivariateGaussian 0 Γ))
  have h' := tendstoInDistribution_comp_of_map_eq (μ := M.QM η)
    (z := fun k ω => toEuclideanCLM (𝕜 := ℝ) (W (φ k))⁻¹ (z (φ k) ω))
    (fun k => hY.white_meas (φ k)) (fun k => hY.white_law (φ k)) h
  exact tendstoInDistribution_congr_ae (fun k => (hY.Z_eq (φ k)).symm) h'

/-- **LAN at `η`** for a model Gaussian at `η`, under (H1) `‖E n uₙ‖ → 0`, (H2) `tr(Rₙ²) → 0` (for every sup-bounded
`uₙ`), (H3) `tr(D_a²) ≤ C` and `‖D n a‖ → 0`. -/
theorem lan (hY : M.IsGaussianAt z η W E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) : M.LAN η :=
  ⟨fun u hu => hY.lan_expansion h1 h2 hC u hu, fun φ Γ hφ hΓ => hY.lan_score hC hnorm φ Γ hφ hΓ⟩

end P2Model.IsGaussianAt

/-! ### Differences of Gaussian scores -/

section ScoreDiff

variable {m : ℕ → ℕ} {q : ℕ}

/-- Coordinates of a difference of Gaussian scores:
`gScore D' (W⁻¹y)ₐ - gScore D yₐ = ½(yᵀ(W⁻ᵀD'ₐW⁻¹ - Dₐ)y - (tr D'ₐ - tr Dₐ))`. -/
lemma gScore_sub_eq (D D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin (m n))) (a : Fin q) :
    gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ y) a - gScore D n y a =
      (quadForm (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) y - ((D' n a).trace - (D n a).trace)) / 2 := by
  simp only [gScore, quadForm_toEuclideanCLM, quadForm_sub']
  ring

/-- **Difference of Gaussian scores is `o_P(1)` under `N(0, I)`**: with `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`, if `D`, `D'` are
symmetric, `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`, then `‖gScore D'(Wₙ⁻¹y) - gScore D y‖ = o_P(1)` (Euclidean
norm in `P2Vec q`) under `N(0, I)`. -/
theorem convP_norm_gScore_sub {D D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hD : ∀ n a, (D n a)ᵀ = D n a) (hD' : ∀ n a, (D' n a)ᵀ = D' n a)
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) :
    ConvP (fun _ => multivariateGaussian 0 1) (fun n (y : EuclideanSpace ℝ (Fin (m n))) =>
      ‖(WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ y)) : P2Vec q) -
        WithLp.toLp 2 (gScore D n y)‖) := by
  have hMs : ∀ n a, (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)ᵀ = ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a :=
    fun n a => by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hD' n a, hD n a, Matrix.mul_assoc]
  have hc : ∀ a, Tendsto (fun n => ((D' n a).trace - (D n a).trace) -
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a).trace) atTop (𝓝 0) := fun a =>
    (hshift a).congr fun n => by rw [trace_sub]; ring
  have h := convP_norm_half_quadForm_sub hMs htrM hc
  obtain ⟨K, hK0, hK⟩ := norm_toLp_le q
  refine (h.const_mul K).of_abs_le fun n y => ?_
  rw [abs_norm, abs_mul, abs_of_nonneg hK0, abs_norm]
  have e : (WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ y)) : P2Vec q) -
      WithLp.toLp 2 (gScore D n y) = WithLp.toLp 2 (fun a =>
        (quadForm (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) y - ((D' n a).trace - (D n a).trace)) / 2) := by
    ext a
    simp only [PiLp.sub_apply]
    exact gScore_sub_eq D D' W n y a
  rw [e]
  exact hK _

end ScoreDiff

/-! ### The conjuncts of `P2LkMain.c` -/

namespace P2Model.IsGaussianAt

variable {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))} {η : P2Vec r}
  {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **(c1) Continuity of the information**: if `M` is whitened Gaussian at `η₀` (derivative matrices `D`,
`tr(Dₐ²) ≤ C`) and Gaussian at `η` (derivative matrices `D'`) with `tr((D'ₐ - Dₐ)²) → 0`, then
`Γₙ(η) - Γₙ(η₀) → 0`. -/
theorem tendsto_Γn_sub (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) :
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.sub_apply, hY.Γ_eq, hG.Γ_eq]
  exact tendsto_gInfo_sub hG.D_symm hY.D_symm hΔ hC i j

/-- **(c2) Continuity of the score under the truth**: if moreover `Zₙ(η) = gScore D' ∘ Wₙ⁻¹zₙ` also
`M.QM M.η0`-a.e., then under `tr(Mₙₐ²) → 0`, `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0` (`Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`),
`Zₙ(η) - Zₙ(η₀) → 0` in `M.QM M.η0`-measure. -/
theorem tendstoInMeasure_score_sub_base (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (hZ0 : ∀ n, M.Z n η =ᵐ[M.QM M.η0]
      fun ω => WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω))))
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) :
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have h := convP_norm_gScore_sub (q := q) hG.D_symm hY.D_symm htrM hshift
  have hP : (fun _ : ℕ => (multivariateGaussian 0 1 : Measure (EuclideanSpace ℝ (Fin _)))) =
      fun n => (M.QM M.η0).map (z n) := funext fun n => (hG.law n).symm
  rw [hP] at h
  have hpull := convP_comp_of_map (M.QM M.η0) hG.z_meas h
  rw [tendstoInMeasure_zero_iff_convP_norm]
  refine hpull.congr_abs (Eventually.of_forall fun n => ?_)
  filter_upwards [hZ0 n, hG.Z_eq n] with ω h1 h2
  rw [h1, h2]

/-- **(c3) Mutual contiguity** of the laws of the data at `(ϑ₀, η)` and `(ϑ₀, η₀)`: if the data are a measurable
function `gₙ` of `zₙ` a.e. under `M.QM η` and `M.QM M.η0`, and `Fₙ = WₙWₙᵀ - 1` satisfies `‖Fₙ‖ ≤ ½`, `tr(Fₙ²) ≤ C`
eventually, then `P2MutContig (Pn n 0 η) (Pn n 0 η₀)`. -/
theorem p2MutContig (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)) (hg : ∀ n, Measurable (g n))
    (hdata0 : ∀ n, M.data n =ᵐ[M.QM M.η0] fun ω => g n (z n ω))
    (hdata : ∀ n, M.data n =ᵐ[M.QM η] fun ω => g n (z n ω))
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) := by
  have hF : ∀ n, (W n * (W n)ᵀ - 1).IsHermitian := fun n =>
    isHermitian_of_transpose_eq (by simp [Matrix.transpose_sub, Matrix.transpose_mul])
  have hc := mutContig_multivariateGaussian_one_add (fun n => W n * (W n)ᵀ - 1) hF hnorm htr
  have e : ∀ n, 1 + (W n * (W n)ᵀ - 1) = W n * (W n)ᵀ := fun n => add_sub_cancel _ _
  simp only [e] at hc
  have hPη : ∀ n, M.Pn n 0 η = (multivariateGaussian 0 (W n * (W n)ᵀ)).map (g n) := fun n => by
    rw [← M.Q_data, Measure.map_congr (hdata n), ← hY.law n,
      AEMeasurable.map_map_of_aemeasurable (hg n).aemeasurable (hY.z_meas n)]
    rfl
  have hP0 : ∀ n, M.Pn n 0 M.η0 = (multivariateGaussian 0 1).map (g n) := fun n => by
    rw [← M.Q_data, Measure.map_congr (hdata0 n), ← hG.law n,
      AEMeasurable.map_map_of_aemeasurable (hg n).aemeasurable (hG.z_meas n)]
    rfl
  constructor
  · intro A hA h
    simp only [hPη, hP0, Measure.map_apply (hg _) (hA _)] at h ⊢
    exact hc.2 (fun n => g n ⁻¹' A n) h
  · intro A hA h
    simp only [hPη, hP0, Measure.map_apply (hg _) (hA _)] at h ⊢
    exact hc.1 (fun n => g n ⁻¹' A n) h

/-- **(c4, second part) Continuity of the score under `P_{ϑ₀,η}`**: if moreover `Zₙ(η₀) = gScore D ∘ zₙ` also
`M.QM η`-a.e., then under the conditions of `tendstoInMeasure_score_sub_base` (without its `hZ0`) and the contiguity
condition of `p2MutContig` on `Fₙ = WₙWₙᵀ - 1`, `Zₙ(η) - Zₙ(η₀) → 0` in `M.QM η`-measure. -/
theorem tendstoInMeasure_score_sub (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (hZη : ∀ n, M.Z n M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 (gScore D n (z n ω)))
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have h := convP_norm_gScore_sub (q := q) hG.D_symm hY.D_symm htrM hshift
  have hF : ∀ n, (W n * (W n)ᵀ - 1).IsHermitian := fun n =>
    isHermitian_of_transpose_eq (by simp [Matrix.transpose_sub, Matrix.transpose_mul])
  have hc := mutContig_multivariateGaussian_one_add (fun n => W n * (W n)ᵀ - 1) hF hnorm htr
  have e : ∀ n, 1 + (W n * (W n)ᵀ - 1) = W n * (W n)ᵀ := fun n => add_sub_cancel _ _
  simp only [e] at hc
  have h' := h.of_contig hc.1
  have hP : (fun n => multivariateGaussian 0 (W n * (W n)ᵀ)) = fun n => (M.QM η).map (z n) :=
    funext fun n => (hY.law n).symm
  rw [hP] at h'
  have hpull := convP_comp_of_map (M.QM η) hY.z_meas h'
  rw [tendstoInMeasure_zero_iff_convP_norm]
  refine hpull.congr_abs (Eventually.of_forall fun n => ?_)
  filter_upwards [hY.Z_eq n, hZη n] with ω h1 h2
  rw [h1, h2]

end P2Model.IsGaussianAt

/-! ### The field `P2LkMain.c` -/

/-- **The Gaussian conditions of `P2LkMain.c` at `η`**, relative to a whitened Gaussian model at `η₀` with data `z` and
derivative matrices `D`: `M` is Gaussian at `η` (`IsGaussianAt z η W E' D'`), and
* the data are a measurable function `gₙ` of `zₙ`, a.e. under `M.QM M.η0` and `M.QM η`;
* the cross identifications: `Zₙ(η) = gScore D' ∘ Wₙ⁻¹zₙ` `M.QM M.η0`-a.e., `Zₙ(η₀) = gScore D ∘ zₙ` `M.QM η`-a.e.;
* (H1)–(H3) for `E'`, `D'`, and `‖D'ₙₐ‖ → 0`;
* information: `tr((D'ₐ - Dₐ)²) → 0`;
* contiguity: `Fₙ = WₙWₙᵀ - 1` has `‖Fₙ‖ ≤ ½`, `tr(Fₙ²) ≤ C` eventually;
* score: with `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`, `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`. -/
structure P2Model.GaussianCAt {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (η : P2Vec r) (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- Gaussian at `η` -/
  gauss : M.IsGaussianAt z η W E' D'
  /-- the data as a measurable function of `z` -/
  data : ∃ g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ), (∀ n, Measurable (g n)) ∧
    (∀ n, M.data n =ᵐ[M.QM M.η0] fun ω => g n (z n ω)) ∧ (∀ n, M.data n =ᵐ[M.QM η] fun ω => g n (z n ω))
  /-- the score at `η` under the truth -/
  Z_eq0 : ∀ n, M.Z n η =ᵐ[M.QM M.η0]
    fun ω => WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)))
  /-- the score at `η₀` under `P_{ϑ₀,η}` -/
  Z0_eq : ∀ n, M.Z n M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 (gScore D n (z n ω))
  /-- (H1) at `η` -/
  h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E' n (u n)‖) atTop (𝓝 0)
  /-- (H2) at `η` -/
  h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
    Tendsto (fun n => (gRem E' D' n (u n) * gRem E' D' n (u n)).trace) atTop (𝓝 0)
  /-- (H3) at `η`: bounded traces -/
  hC : ∃ C, ∀ n a, (D' n a * D' n a).trace ≤ C
  /-- (H3) at `η`: vanishing spectral norms -/
  hnormD : ∀ a, Tendsto (fun n => ‖D' n a‖) atTop (𝓝 0)
  /-- information condition -/
  hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0)
  /-- contiguity condition: operator norm -/
  hnormF : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2
  /-- contiguity condition: trace -/
  htrF : ∃ C, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C
  /-- score condition: traces -/
  htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
    (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0)
  /-- score condition: shifts -/
  hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)

/-- **`P2LkMain.c` holds for Gaussian models**: let `M` be whitened Gaussian at `η₀` (`IsGaussian M z E D`,
`tr(Dₐ²) ≤ C`), and suppose that at every `η` with `M.HypC nobs η` the conditions `GaussianCAt z D η (W η) (E' η) (D' η)`
hold, and that `P_{ϑ₀,η} ◁ P_{ϑ₀,ηs}` (laws on `M.Ω`) for any two such `η`, `ηs`. Then for every `η` with
`M.HypC nobs η`: `Γₙ(η) - Γₙ(η₀) → 0`; `Zₙ(η) - Zₙ(η₀) → 0` in `P₀`-measure; `P2MutContig (Pn n 0 η) (Pn n 0 η₀)`;
`M.LAN η`; `Zₙ(η) - Zₙ(η₀) → 0` in `P_{ϑ₀,η}`-measure; and `Expand T ηs → Expand T η` for every `ηs` with
`M.HypC nobs ηs`. The premise `HypC` is used for the eigenvalue bound (F4) on `Γₙ(η₀)` (sixth conjunct) and to select
the points where the conditions are assumed. -/
theorem p2LkMain_c_of_gaussian {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (nobs : ℕ → ℝ)
    (W : P2Vec r → ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : P2Vec r → ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : P2Vec r → ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hη : ∀ η, M.HypC nobs η → M.GaussianCAt z D η (W η) (E' η) (D' η))
    (hcont : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs →
      Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η)) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T ηs → M.Expand T η) := by
  have c5 : ∀ η, M.HypC nobs η →
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := fun η hH => by
    have h := hη η hH
    obtain ⟨Cf, hCf⟩ := h.htrF
    exact h.gauss.tendstoInMeasure_score_sub hG h.Z0_eq h.htrM h.hshift h.hnormF hCf
  intro η hH
  have h := hη η hH
  obtain ⟨g, hg, hd0, hd⟩ := h.data
  obtain ⟨Cf, hCf⟩ := h.htrF
  refine ⟨h.gauss.tendsto_Γn_sub hG h.hΔ hC,
    h.gauss.tendstoInMeasure_score_sub_base hG h.Z_eq0 h.htrM h.hshift,
    h.gauss.p2MutContig hG g hg hd0 hd h.hnormF hCf,
    h.gauss.lan h.h1 h.h2 h.hC h.hnormD, c5 η hH, ?_⟩
  intro ηs hHs T hT
  obtain ⟨c, C, hc, hev, -⟩ := hH.1.2.2.1
  exact M.expand_transfer (hcont η ηs hH hHs) (c5 ηs hHs) (c5 η hH) (inv_nonneg.2 hc.le)
    (hev.mono fun n hn v => P2_inv_bound hc hn v) hT

end GaussianLean.Skeleton
