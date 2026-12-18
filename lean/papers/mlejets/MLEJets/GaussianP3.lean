import MLEJets.Skeleton.Part3
import MLEJets.GaussianP2
import MLEJets.GaussianPartC5
import MLEJets.GaussianP2C

/-!
# Parts (a) and (c) of `thm:lk-main` (Part 3 skeleton) for Gaussian models

Bridge between the whitened Gaussian experiment of `AsymptoticStats.GaussianLAN` / `AsymptoticStats.GaussianScore` and
the Part 3 skeleton `MLEJets.Skeleton.Part3` (`P3Model`, `P3Model.LAN`, `P3LkMain.a`, `P3LkMain.c`), mirroring
`MLEJets.GaussianP2` (part (a)) and `MLEJets.GaussianPartC`, `MLEJets.GaussianPartC5` (part (c)).

## Part (a)

* `P3Model.lan_of_whitened`: `M.LAN η` from data `yₙ` with law `N(0, I)` under `M.QM η`, rebased log-likelihood
  `L n u η - L n 0 η = gLogLik E ∘ yₙ`, score `gScore D ∘ yₙ`, `Γₙ(η) = gInfo D`, under (H1)–(H3), `‖D n a‖ → 0`;
* `P3Model.IsGaussian` (same fields as `P2Model.IsGaussian`), `P3Model.IsGaussian.lan`;
* `p3LkMain_a_of_gaussian`: `M.Local nobs → M.LAN M.η0` (premise unused).

## Part (c)

* General: `tendstoInMeasure_zero_iff_convP_norm`, `contig_const_of_absolutelyContinuous` (`ν ≪ μ` gives
  contiguity of the constant sequences), `p3Contig_map` (contiguity of image laws), `norm_toLp_le_card_mul`,
  `P3qf_eq_inner`, `P3act_inv_le_of_eigIn` (`|Γ⁻¹v| ≤ c⁻¹|v|` from `P3EigIn Γ c C`).
* `P3Model.IsGaussianAt z D g η W E' D'`: Gaussian at `(ϑ₀, η)` relative to the `η₀`-whitened data `z`
  (`zₙ ~ Wₙ N(0,I)` under `P_{ϑ₀,η}`, data `= gₙ(zₙ)`, rebased log-likelihood `gLogLik E' ∘ Wₙ⁻¹zₙ`, scores, information).
  Conjuncts: `info_sub_tendsto` (1), `score_sub_tendstoInMeasure_base` (2), `mutContig` (3), `lan` (4),
  `score_sub_tendstoInMeasure` (5); `P3Model.expand_transfer` (6, generic, needs contiguity on `M.Ω`).
* `P3Model.GaussianAtConds`, `P3Model.GaussianNear`: the bundled explicit matrix conditions at `η`.
* `p3LkMain_c_of_gaussian`: the field `P3LkMain.c`, from `IsGaussian z E D`, `tr(D²) ≤ C`, `GaussianNear z D η`
  at every `η` with `HypC`, and `QM η ≪ QM ηs` for `η, ηs` with `HypC` (only for the sixth conjunct).

Matrix norms are spectral norms (`Matrix.Norms.L2Operator`).
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open scoped Matrix.Norms.L2Operator

/-! ### LAN at a base point from whitened data -/

namespace P3Model

variable {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}

/-- The inner product with the score and the quadratic form in `P3Vec q` are the dot products of
`AsymptoticStats.GaussianLAN`. -/
lemma inner_sub_P3qf (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (u : P3Vec q) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (m n))) :
    inner ℝ u (WithLp.toLp 2 (gScore D n x)) - 1 / 2 * P3qf (gInfo D n) u =
      WithLp.ofLp u ⬝ᵥ gScore D n x - (WithLp.ofLp u ⬝ᵥ (gInfo D n *ᵥ WithLp.ofLp u)) / 2 := by
  simp only [PiLp.inner_apply, P3qf, dotProduct, RCLike.inner_apply, conj_trivial]
  ring_nf
  simp [mul_comm]
  ring

/-- **LAN at a base point `(ϑ₀, η)` from whitened data.** Let `y n : M.Ω → ℝ^{m n}` be data with law `N(0, I)` under
`M.QM η`, such that the rebased log-likelihood `L n u η - L n 0 η` is a.e. `gLogLik E n u ∘ y n`, the score
`M.Z n η` is a.e. `gScore D n ∘ y n` and `M.Γn n η = gInfo D n` (`E`, `D` symmetric). Then under (H1) `‖E n uₙ‖ → 0`,
(H2) `tr(Rₙ²) → 0` (sup-bounded `uₙ`), (H3) `tr(D_a²) ≤ C` and `‖D n a‖ → 0`, `M.LAN η`. -/
theorem lan_of_whitened (η : P3Vec r) (y : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hy : ∀ n, AEMeasurable (y n) (M.QM η)) (hlaw : ∀ n, (M.QM η).map (y n) = multivariateGaussian 0 1)
    (hL : ∀ n (u : P3Vec q), ∀ᵐ ω ∂M.QM η,
      M.L n u η ω - M.L n 0 η ω = gLogLik E n (WithLp.ofLp u) (y n ω))
    (hZ : ∀ n, M.Z n η =ᵐ[M.QM η] fun ω => WithLp.toLp 2 (gScore D n (y n ω)))
    (hΓ : ∀ n, M.Γn n η = gInfo D n) (hE : ∀ n u, (E n u)ᵀ = E n u) (hD : ∀ n a, (D n a)ᵀ = D n a)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) : M.LAN η := by
  refine ⟨fun u hu => ?_, fun φ Γ hφ hΓφ => ?_⟩
  · obtain ⟨T, hT⟩ := hu
    set v : ℕ → Fin q → ℝ := fun n => WithLp.ofLp (u n) with hv
    have hvT : ∃ T, ∀ n, ‖v n‖ ≤ T := ⟨T, fun n => (norm_ofLp_le_P2Vec (u n)).trans (hT n)⟩
    have hconv := convP_gLogLik_sub hD hE hvT (h1 v hvT) (h2 v hvT) hC
    have hP : (fun n => (M.QM η).map (y n)) = fun n => multivariateGaussian 0 1 := funext hlaw
    rw [← hP] at hconv
    have hpull := convP_comp_of_map (M.QM η) hy hconv
    have hfin := hpull.congr_abs (X := fun n ω => M.L n (u n) η ω - M.L n 0 η ω -
          (inner ℝ (u n) (M.Z n η ω) - (1 / 2) * P3qf (M.Γn n η) (u n))) <|
      Eventually.of_forall fun n => by
        filter_upwards [hL n (u n), hZ n] with ω hL' hZ'
        rw [hL', hZ', hΓ, inner_sub_P3qf]
    exact (convP_const_iff_tendstoInMeasure _ _).1 hfin
  · have hΓ' : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ) := by
      simpa only [hΓ] using hΓφ
    have h := tendstoInDistribution_gScore_comp D hD hnorm hC hφ hΓ'
      (HasLaw.id (μ := multivariateGaussian 0 Γ))
    have h' := tendstoInDistribution_comp_of_map_eq (μ := M.QM η) (z := fun k => y (φ k))
      (fun k => hy (φ k)) (fun k => hlaw (φ k)) h
    exact tendstoInDistribution_congr_ae (fun k => (hZ (φ k)).symm) h'

end P3Model

/-! ### Gaussian models at `η₀` and part (a) -/

/-- A Part 3 model is a **whitened Gaussian model at `η₀`** with whitened data `z n : M.Ω → ℝ^{m n}`, perturbations `E`
and derivative matrices `D`: under `M.QM M.η0` the law of `z n` is `N(0, I)`, the log-likelihood ratio `M.L n u M.η0`
is a.e. `gLogLik E n u ∘ z n`, the normalized score `M.Z n M.η0` is a.e. `gScore D n ∘ z n` (as a vector of `P3Vec q`),
the normalized information is `M.Γn n M.η0 = gInfo D n`, and `E n u`, `D n a` are symmetric.  (Same fields as
`P2Model.IsGaussian`; the whitened data are assumed, not constructed from `M.data`.) -/
structure P3Model.IsGaussian {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- the whitened data are a.e.-measurable -/
  z_meas : ∀ n, AEMeasurable (z n) (M.QM M.η0)
  /-- the law of the whitened data is `N(0, I)` -/
  law : ∀ n, (M.QM M.η0).map (z n) = multivariateGaussian 0 1
  /-- the log-likelihood ratio is `gLogLik E` of the whitened data -/
  L_eq : ∀ n (u : P3Vec q), ∀ᵐ ω ∂M.QM M.η0, M.L n u M.η0 ω = gLogLik E n (WithLp.ofLp u) (z n ω)
  /-- the normalized score is `gScore D` of the whitened data -/
  Z_eq : ∀ n, M.Z n M.η0 =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2 (gScore D n (z n ω))
  /-- the normalized information is `gInfo D` -/
  Γ_eq : ∀ n, M.Γn n M.η0 = gInfo D n
  /-- the perturbations are symmetric -/
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  /-- the derivative matrices are symmetric -/
  D_symm : ∀ n a, (D n a)ᵀ = D n a

namespace P3Model.IsGaussian

variable {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **LAN at `η₀`** for a Gaussian Part 3 model, under (H1) `‖E n uₙ‖ → 0`, (H2) `tr(Rₙ²) → 0` (for every sup-bounded
`uₙ : Fin q → ℝ`), (H3) `tr(D_a²) ≤ C` and `‖D n a‖ → 0` (`L n 0 η₀ = 0` by `M.L_base`). -/
theorem lan (hG : M.IsGaussian z E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) : M.LAN M.η0 :=
  M.lan_of_whitened M.η0 z E D hG.z_meas hG.law
    (fun n u => (hG.L_eq n u).mono fun ω h => by rw [h, M.L_base, sub_zero])
    hG.Z_eq hG.Γ_eq hG.E_symm hG.D_symm h1 h2 hC hnorm

end P3Model.IsGaussian

/-- **`P3LkMain.a` holds for Gaussian models**: if `M` is a whitened Gaussian model at `η₀` satisfying (H1)–(H3) and
`‖D n a‖ → 0`, then `M.Local nobs → M.LAN M.η0` for every `nobs` (the premise is not used). -/
theorem p3LkMain_a_of_gaussian {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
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

/-! ### General lemmas for part (c) -/

section General

-- `tendstoInMeasure_zero_iff_convP_norm` and `contig_const_of_absolutelyContinuous` come from `MLEJets.GaussianP2C`.

/-- **Contiguity of image laws**: if `Contig μ ν` on `ℝ^{m n}` and each `gₙ` is measurable, then
`P3Contig (μ.map g) (ν.map g)` on the data spaces. -/
theorem p3Contig_map {m N : ℕ → ℕ} {μ ν : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))}
    (h : Contig μ ν) {g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (N n) → ℝ)} (hg : ∀ n, Measurable (g n)) :
    P3Contig (fun n => (μ n).map (g n)) (fun n => (ν n).map (g n)) := by
  intro A hA h0
  simp only [Measure.map_apply (hg _) (hA _)] at h0 ⊢
  exact h (fun n => g n ⁻¹' A n) h0

/-- The Euclidean norm of a vector is at most `q` times its sup norm. -/
lemma norm_toLp_le_card_mul {q : ℕ} (v : Fin q → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin q))‖ ≤ q * ‖v‖ := by
  have hq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ q := by exact_mod_cast h
      nlinarith
  have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin q))‖ ^ 2 ≤ (q * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin q)) i‖ ^ 2 ≤ ∑ _i : Fin q, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have := norm_le_pi_norm v i
            gcongr
      _ = q * ‖v‖ ^ 2 := by simp
      _ ≤ q ^ 2 * ‖v‖ ^ 2 := by gcongr
      _ = (q * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- The quadratic form `P3qf A u` is `⟪u, A u⟫`. -/
lemma P3qf_eq_inner {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (u : P3Vec q) :
    P3qf A u = inner ℝ u (P3act A u) := by
  simp [P3qf, P3act_apply, PiLp.inner_apply, dotProduct, mulVec, mul_comm]

/-- **Bound on the inverse information** from the eigenvalue condition: if `c|u|² ≤ uᵀAu` with `c > 0`, then `A` is
invertible and `|A⁻¹v| ≤ c⁻¹|v|`. -/
theorem P3act_inv_le_of_eigIn {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (hc : 0 < c) (hA : P3EigIn A c C)
    (v : P3Vec q) : ‖P3act A⁻¹ v‖ ≤ c⁻¹ * ‖v‖ := by
  have key : ∀ x : P3Vec q, c * ‖x‖ ≤ ‖P3act A x‖ := by
    intro x
    have h1 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖P3act A x‖ :=
      ((hA x).1.trans_eq (P3qf_eq_inner A x)).trans (real_inner_le_norm _ _)
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · nlinarith
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h := key (WithLp.toLp 2 (x - y))
    have : P3act A (WithLp.toLp 2 (x - y)) = 0 := by
      have h0 : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
      rw [P3act_apply]; ext i
      simpa [mulVec, dotProduct] using congrFun h0 i
    rw [this, norm_zero] at h
    have hn : ‖(WithLp.toLp 2 (x - y) : P3Vec q)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (x - y) : P3Vec q)]) (norm_nonneg _)
    have : (WithLp.toLp 2 (x - y) : P3Vec q) = 0 := norm_eq_zero.1 hn
    have : x - y = 0 := by simpa using congrArg WithLp.ofLp this
    exact sub_eq_zero.1 this
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hv : P3act A (P3act A⁻¹ v) = v := by
    simp only [P3act]
    rw [toEuclideanCLM_toEuclideanCLM, mul_nonsing_inv _ hdet, map_one]; rfl
  have := key (P3act A⁻¹ v)
  rw [hv] at this
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

end General

/-! ### Gaussian models at a general nuisance value -/

/-- A Part 3 model is **Gaussian at `(ϑ₀, η)` relative to the `η₀`-whitened data `z`**, with data map `g`, whitening
matrices `W`, perturbations `E'` and derivative matrices `D'` (`D` are the derivative matrices at `η₀`):
* `Wₙ` is invertible and the law of `zₙ` under `P_{ϑ₀,η}` is `Wₙ(N(0, I))`;
* the data are `gₙ(zₙ)` a.e. under `P_{ϑ₀,η}` and `P_{ϑ₀,η₀}`, with `gₙ` measurable;
* the rebased log-likelihood `L n u η - L n 0 η` (the skeleton's `L` is relative to the truth `P_{0,η₀}`) is a.e.
  `gLogLik E' n u (Wₙ⁻¹zₙ)` under `P_{ϑ₀,η}`;
* the score `Zₙ(η)` is a.e. `gScore D' n (Wₙ⁻¹zₙ)` under both `P_{ϑ₀,η}` and `P_{ϑ₀,η₀}`, and the score
  `Zₙ(η₀)` is a.e. `gScore D n zₙ` under `P_{ϑ₀,η}` too;
* `Γₙ(η) = gInfo D'`, and `E' n u`, `D' n a` are symmetric. -/
structure P3Model.IsGaussianAt {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)) (η : P3Vec r)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  /-- the whitening matrices are invertible -/
  W_det : ∀ n, IsUnit (W n).det
  /-- the `η₀`-whitened data are a.e.-measurable under `P_{ϑ₀,η}` -/
  z_meas : ∀ n, AEMeasurable (z n) (M.QM η)
  /-- the law of the `η₀`-whitened data under `P_{ϑ₀,η}` is `Wₙ(N(0, I))` -/
  law : ∀ n, (M.QM η).map (z n) = (multivariateGaussian 0 1).map (toEuclideanCLM (𝕜 := ℝ) (W n))
  /-- the data map is measurable -/
  g_meas : ∀ n, Measurable (g n)
  /-- the data are `gₙ(zₙ)` under `P_{ϑ₀,η}` -/
  data_eq : ∀ n, M.data n =ᵐ[M.QM η] fun ω => g n (z n ω)
  /-- the data are `gₙ(zₙ)` under `P_{ϑ₀,η₀}` -/
  data_eq0 : ∀ n, M.data n =ᵐ[M.QM M.η0] fun ω => g n (z n ω)
  /-- the rebased log-likelihood ratio is `gLogLik E'` of the `η`-whitened data `Wₙ⁻¹zₙ` -/
  L_eq : ∀ n (u : P3Vec q), ∀ᵐ ω ∂M.QM η,
    M.L n u η ω - M.L n 0 η ω = gLogLik E' n (WithLp.ofLp u) (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω))
  /-- the score at `η` is `gScore D'` of `Wₙ⁻¹zₙ`, under `P_{ϑ₀,η}` -/
  Z_eq : ∀ n, M.Z n η =ᵐ[M.QM η]
    fun ω => WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)))
  /-- the score at `η` is `gScore D'` of `Wₙ⁻¹zₙ`, under `P_{ϑ₀,η₀}` -/
  Z_eq0 : ∀ n, M.Z n η =ᵐ[M.QM M.η0]
    fun ω => WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)))
  /-- the score at `η₀` is `gScore D` of `zₙ`, under `P_{ϑ₀,η}` -/
  Z0_eq : ∀ n, M.Z n M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 (gScore D n (z n ω))
  /-- the information at `η` is `gInfo D'` -/
  Γ_eq : ∀ n, M.Γn n η = gInfo D' n
  /-- the perturbations are symmetric -/
  E_symm : ∀ n u, (E' n u)ᵀ = E' n u
  /-- the derivative matrices are symmetric -/
  D_symm : ∀ n a, (D' n a)ᵀ = D' n a

namespace P3Model.IsGaussianAt

variable {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)} {η : P3Vec r}
  {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The `η`-whitened data `Wₙ⁻¹zₙ` have law `N(0, I)` under `P_{ϑ₀,η}`. -/
lemma law_whitened (hY : M.IsGaussianAt z D g η W E' D') (n : ℕ) :
    (M.QM η).map (fun ω => toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)) = multivariateGaussian 0 1 := by
  have hc : Measurable (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹) := (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹).continuous.measurable
  have e1 : (M.QM η).map (fun ω => toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)) =
      ((M.QM η).map (z n)).map (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹) :=
    (AEMeasurable.map_map_of_aemeasurable hc.aemeasurable (hY.z_meas n)).symm
  rw [e1, hY.law, Measure.map_map hc (toEuclideanCLM (𝕜 := ℝ) (W n)).continuous.measurable]
  have : (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ ∘ toEuclideanCLM (𝕜 := ℝ) (W n)) = id := by
    funext y
    exact (euclideanMEquiv (W n) (hY.W_det n)).symm_apply_apply y
  rw [this, Measure.map_id]

/-- **LAN at `η`** (conjunct `M.LAN η` of `P3LkMain.c`) for a model Gaussian at `η`, under (H1)–(H3) and
`‖D' n a‖ → 0` for `E'`, `D'`. -/
theorem lan (hY : M.IsGaussianAt z D g η W E' D')
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E' n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E' D' n (u n) * gRem E' D' n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D' n a * D' n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D' n a‖) atTop (𝓝 0)) : M.LAN η :=
  M.lan_of_whitened η (fun n ω => toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ (z n ω)) E' D'
    (fun n => (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹).continuous.measurable.comp_aemeasurable (hY.z_meas n))
    hY.law_whitened hY.L_eq hY.Z_eq hY.Γ_eq hY.E_symm hY.D_symm h1 h2 hC hnorm

/-- The law of the data under `P_{ϑ₀,η}` is the image of `N(0, WₙWₙᵀ)` under `gₙ`. -/
lemma pn_eq (hY : M.IsGaussianAt z D g η W E' D') (n : ℕ) :
    M.Pn n 0 η = (multivariateGaussian 0 (W n * (W n)ᵀ)).map (g n) := by
  rw [← M.Q_data n η, Measure.map_congr (hY.data_eq n), show (fun ω => g n (z n ω)) = g n ∘ z n from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (hY.g_meas n).aemeasurable (hY.z_meas n), hY.law,
    map_multivariateGaussian _ _ PosSemidef.one, Matrix.mul_one]

/-- The law of the data under `P_{ϑ₀,η₀}` is the image of `N(0, I)` under `gₙ`. -/
lemma pn_eq0 (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D') (n : ℕ) :
    M.Pn n 0 M.η0 = (multivariateGaussian 0 1).map (g n) := by
  rw [← M.Q_data n M.η0, Measure.map_congr (hY.data_eq0 n),
    show (fun ω => g n (z n ω)) = g n ∘ z n from rfl, ← AEMeasurable.map_map_of_aemeasurable (hY.g_meas n).aemeasurable (hG.z_meas n), hG.law]

/-- Mutual contiguity of the whitened laws `N(0, I)` and `N(0, WₙWₙᵀ)` if `Fₙ = WₙWₙᵀ - 1` satisfies `‖Fₙ‖ ≤ ½` and
`tr(Fₙ²) ≤ C` eventually. -/
lemma mutContig_whitened (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    MutContig (Ω := fun n => EuclideanSpace ℝ (Fin (m n))) (fun _ => multivariateGaussian 0 1)
      (fun n => multivariateGaussian 0 (W n * (W n)ᵀ)) := by
  have hF : ∀ n, (W n * (W n)ᵀ - 1).IsHermitian := fun n =>
    isHermitian_of_transpose_eq (by simp [Matrix.transpose_sub, Matrix.transpose_mul])
  have h := mutContig_multivariateGaussian_one_add (fun n => W n * (W n)ᵀ - 1) hF hnorm htr
  have e : ∀ n, 1 + (W n * (W n)ᵀ - 1) = W n * (W n)ᵀ := fun n => add_sub_cancel _ _
  simpa only [e] using h

/-- **Mutual contiguity** (conjunct 3 of `P3LkMain.c`): `P3MutContig (Pn · 0 η) (Pn · 0 η₀)` if `Fₙ = WₙWₙᵀ - 1`
satisfies `‖Fₙ‖ ≤ ½` and `tr(Fₙ²) ≤ C` eventually. -/
theorem mutContig (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) := by
  have h := mutContig_whitened hnorm htr
  have e : (fun n => M.Pn n 0 η) = fun n => (multivariateGaussian 0 (W n * (W n)ᵀ)).map (g n) :=
    funext hY.pn_eq
  have e0 : (fun n => M.Pn n 0 M.η0) = fun n => (multivariateGaussian 0 1).map (g n) :=
    funext (hY.pn_eq0 hG)
  rw [e, e0]
  exact ⟨p3Contig_map h.2 hY.g_meas, p3Contig_map h.1 hY.g_meas⟩

/-- **Continuity of the information** (conjunct 1 of `P3LkMain.c`): `Γₙ(η) - Γₙ(η₀) → 0` if
`tr((D'ₐ - Dₐ)²) → 0` and `tr(Dₐ²) ≤ C`. -/
theorem info_sub_tendsto (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) :
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.sub_apply, hY.Γ_eq, hG.Γ_eq, Matrix.zero_apply]
  exact tendsto_gInfo_sub hG.D_symm hY.D_symm hΔ hC i j

/-- **Difference of whitened scores** under `N(0, I)`: `‖gScore D' (Wₙ⁻¹y) - gScore D y‖ = o_P(1)` (Euclidean norm)
if `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` satisfies `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`. -/
theorem convP_scoreDiff (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) :
    ConvP (fun _ => multivariateGaussian 0 1) (fun n (y : EuclideanSpace ℝ (Fin (m n))) =>
      ‖(WithLp.toLp 2 (gScore D' n (toEuclideanCLM (𝕜 := ℝ) (W n)⁻¹ y)) : P3Vec q) -
        WithLp.toLp 2 (gScore D n y)‖) := by
  have hMs : ∀ n a, (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)ᵀ = ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a :=
    fun n a => by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hY.D_symm, hG.D_symm, Matrix.mul_assoc]
  have hc : ∀ a, Tendsto (fun n => ((D' n a).trace - (D n a).trace) -
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a).trace) atTop (𝓝 0) := fun a =>
    (hshift a).congr fun n => by rw [trace_sub]; ring
  have h := convP_norm_half_quadForm_sub hMs htrM hc
  refine h.of_abs_le_mul q (Eventually.of_forall fun n => ae_of_all _ fun y => ?_)
  rw [abs_norm, abs_norm, ← WithLp.toLp_sub]
  refine le_of_eq_of_le ?_ (norm_toLp_le_card_mul _)
  congr 3
  funext a
  simp only [Pi.sub_apply, gScore, quadForm_toEuclideanCLM, quadForm_sub']
  ring

/-- **Continuity of the score under `P₀`** (conjunct 2 of `P3LkMain.c`): `Zₙ(η) - Zₙ(η₀) → 0` in
`P_{ϑ₀,η₀}`-probability, under the conditions of `convP_scoreDiff`. -/
theorem score_sub_tendstoInMeasure_base (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) :
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_convP_norm]
  have h := convP_scoreDiff hG hY htrM hshift
  have hP : (fun n => (M.QM M.η0).map (z n)) = fun n => multivariateGaussian 0 1 := funext hG.law
  rw [← hP] at h
  refine (convP_comp_of_map (M.QM M.η0) hG.z_meas h).congr_abs (Eventually.of_forall fun n => ?_)
  filter_upwards [hY.Z_eq0 n, hG.Z_eq n] with ω h1 h2
  rw [h1, h2]

/-- **Continuity of the score under `P_{ϑ₀,η}`** (conjunct 5 of `P3LkMain.c`): `Zₙ(η) - Zₙ(η₀) → 0` in
`P_{ϑ₀,η}`-probability, under the conditions of `convP_scoreDiff` and the contiguity condition of
`mutContig_whitened`. -/
theorem score_sub_tendstoInMeasure (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    (hnorm : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_convP_norm]
  have h := (convP_scoreDiff hG hY htrM hshift).of_contig (mutContig_whitened hnorm htr).1
  have hP : (fun n => (M.QM η).map (z n)) = fun n => multivariateGaussian 0 (W n * (W n)ᵀ) := by
    funext n
    rw [hY.law, map_multivariateGaussian _ _ PosSemidef.one, Matrix.mul_one]
  rw [← hP] at h
  refine (convP_comp_of_map (M.QM η) hY.z_meas h).congr_abs (Eventually.of_forall fun n => ?_)
  filter_upwards [hY.Z_eq n, hY.Z0_eq n] with ω h1 h2
  rw [h1, h2]

end P3Model.IsGaussianAt

/-! ### Transfer of efficient expansions -/

/-- **Transfer of an efficient expansion between base points** (no Gaussianity): if `P_{ϑ₀,η}` is contiguous to
`P_{ϑ₀,ηs}` along sequences of sets (`Contig (fun _ => QM ηs) (fun _ => QM η)`), `Zₙ(ηs) - Zₙ(η₀) = o_P(1)` under
`P_{ϑ₀,ηs}`, `Zₙ(η) - Zₙ(η₀) = o_P(1)` under `P_{ϑ₀,η}` and `|Γₙ(η₀)⁻¹v| ≤ K|v|` eventually (`K ≥ 0`), then
`Expand T ηs → Expand T η`. -/
theorem P3Model.expand_transfer {q r : ℕ} (M : P3Model q r) {η ηs : P3Vec r}
    (hac : Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η))
    (hs : TendstoInMeasure (M.QM ηs) (fun n ω => M.Z n ηs ω - M.Z n M.η0 ω) atTop 0)
    (h : TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᶠ n in atTop, ∀ v, ‖P3act (M.Γn n M.η0)⁻¹ v‖ ≤ K * ‖v‖) (T : ℕ → M.Ω → P3Vec q)
    (hT : M.Expand T ηs) : M.Expand T η := by
  unfold P3Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT hs h ⊢
  have ha := hT.of_contig hac
  have hb := hs.of_contig hac
  have hY := ha.add ((hb.add h).const_mul K)
  refine hY.of_abs_le_ae (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  have hpos : 0 ≤ ‖T n ω - P3act (M.Γn n M.η0)⁻¹ (M.Z n ηs ω)‖ +
      K * (‖M.Z n ηs ω - M.Z n M.η0 ω‖ + ‖M.Z n η ω - M.Z n M.η0 ω‖) := by positivity
  rw [abs_of_nonneg hpos]
  have e : T n ω - P3act (M.Γn n M.η0)⁻¹ (M.Z n η ω) =
      (T n ω - P3act (M.Γn n M.η0)⁻¹ (M.Z n ηs ω)) + P3act (M.Γn n M.η0)⁻¹ (M.Z n ηs ω - M.Z n η ω) := by
    rw [map_sub]; abel
  have htri : ‖M.Z n ηs ω - M.Z n η ω‖ ≤ ‖M.Z n ηs ω - M.Z n M.η0 ω‖ + ‖M.Z n η ω - M.Z n M.η0 ω‖ := by
    calc ‖M.Z n ηs ω - M.Z n η ω‖ ≤ ‖M.Z n ηs ω - M.Z n M.η0 ω‖ + ‖M.Z n M.η0 ω - M.Z n η ω‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by rw [norm_sub_rev (M.Z n M.η0 ω)]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((hn _).trans ?_))
  exact mul_le_mul_of_nonneg_left htri hK0

/-! ### The field `P3LkMain.c` for Gaussian models -/

/-- **Explicit matrix conditions at `η`**: `M` is Gaussian at `(ϑ₀, η)` (`IsGaussianAt z D g η W E' D'`) and
* (H1)–(H3) and `‖D'ₐ‖ → 0` for `E'`, `D'` (LAN at `η`);
* `Fₙ = WₙWₙᵀ - 1` satisfies `‖Fₙ‖ ≤ ½` and `tr(Fₙ²) ≤ CF` eventually (contiguity);
* `tr((D'ₐ - Dₐ)²) → 0` (continuity of the information);
* `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` satisfies `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0` (continuity of the score). -/
structure P3Model.GaussianAtConds {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)) (η : P3Vec r)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop
    extends M.IsGaussianAt z D g η W E' D' where
  /-- (H1) for `E'` -/
  h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E' n (u n)‖) atTop (𝓝 0)
  /-- (H2) for `E'`, `D'` -/
  h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
    Tendsto (fun n => (gRem E' D' n (u n) * gRem E' D' n (u n)).trace) atTop (𝓝 0)
  /-- (H3) for `D'` -/
  hC : ∃ C, ∀ n a, (D' n a * D' n a).trace ≤ C
  /-- spectral norms of `D'` tend to `0` -/
  hnormD : ∀ a, Tendsto (fun n => ‖D' n a‖) atTop (𝓝 0)
  /-- `‖WₙWₙᵀ - 1‖ ≤ ½` eventually -/
  hnormF : ∀ᶠ n in atTop, ‖W n * (W n)ᵀ - 1‖ ≤ 1 / 2
  /-- `tr((WₙWₙᵀ - 1)²)` is eventually bounded -/
  htrF : ∃ C, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C
  /-- `tr((D'ₐ - Dₐ)²) → 0` -/
  hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0)
  /-- `tr(Mₙₐ²) → 0` for `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` -/
  htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
    (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0)
  /-- `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0` -/
  hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)

/-- `M` satisfies the explicit Gaussian conditions at `η` for some data map, whitening and matrices. -/
def P3Model.GaussianNear {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (η : P3Vec r) : Prop :=
  ∃ (g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)) (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ), M.GaussianAtConds z D g η W E' D'

/-- Under the Gaussian conditions at `η`, `Zₙ(η) - Zₙ(η₀) → 0` in `P_{ϑ₀,η}`-probability. -/
lemma P3Model.GaussianNear.score_sub {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))} {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hG : M.IsGaussian z E D) {η : P3Vec r}
    (h : M.GaussianNear z D η) :
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  obtain ⟨g, W, E', D', hc⟩ := h
  obtain ⟨C, hC⟩ := hc.htrF
  exact hc.toIsGaussianAt.score_sub_tendstoInMeasure hG hc.htrM hc.hshift hc.hnormF hC

/-- **`P3LkMain.c` holds for Gaussian models.** Let `M` be a whitened Gaussian model at `η₀`
(`IsGaussian z E D`, with `tr(Dₐ²) ≤ C`), satisfying the explicit Gaussian conditions `GaussianNear z D η` at every
`η` with `HypC nobs η`, and suppose `P_{ϑ₀,η} ≪ P_{ϑ₀,ηs}` on `M.Ω` whenever `HypC nobs η` and `HypC nobs ηs`
(needed for the last conjunct only: estimators `T` are arbitrary functions on `M.Ω`, not of the observed data). Then
for every `η` with `HypC nobs η` the six conjuncts of `P3LkMain.c` hold. -/
theorem p3LkMain_c_of_gaussian {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (nobs : ℕ → ℝ)
    (hnear : ∀ η, M.HypC nobs η → M.GaussianNear z D η)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → M.Expand T η) := by
  intro η hη
  have hn := hnear η hη
  obtain ⟨g, W, E', D', hc⟩ := hn
  obtain ⟨CF, hCF⟩ := hc.htrF
  have hY := hc.toIsGaussianAt
  refine ⟨hY.info_sub_tendsto hG hc.hΔ hC, hY.score_sub_tendstoInMeasure_base hG hc.htrM hc.hshift,
    hY.mutContig hG hc.hnormF hCF, hY.lan hc.h1 hc.h2 hc.hC hc.hnormD,
    hnear η hη |>.score_sub hG, fun ηs hηs T hT => ?_⟩
  obtain ⟨c0, C0, hc0, hev, -⟩ := hη.1.2.2.1
  exact M.expand_transfer (contig_const_of_absolutelyContinuous (hac η ηs hη hηs))
    ((hnear ηs hηs).score_sub hG) ((hnear η hη).score_sub hG) (inv_nonneg.2 hc0.le)
    (hev.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) T hT

end GaussianLean.Skeleton
