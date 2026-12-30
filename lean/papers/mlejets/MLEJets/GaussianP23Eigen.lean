import MLEJets.GaussianP3
import MLEJets.GaussianPartCEigen

/-!
# Part (c) of `thm:lk-main` (Part 2 and Part 3 skeletons) under a spectral condition, with a `W`-invariant `c1`

`MLEJets.GaussianP2C` and `MLEJets.GaussianP3` prove the field `c` of `P2LkMain` / `P3LkMain` for Gaussian models
under the contiguity condition `‖WₙWₙᵀ - I‖ ≤ ½` (spectral norm) and the information condition `tr((D'ₐ - Dₐ)²) → 0`.
Both depend on the choice of the whitening `Wₙ`, which the law only determines up to `Wₙ ↦ WₙO` (`O` orthogonal, with
`E' ↦ OᵀE'O`, `D' ↦ OᵀD'O`). This file mirrors `MLEJets.GaussianPartCEigen` (done there for the `Exper` skeleton):

* contiguity under the spectral condition: eventually `c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x ≤ C₁ xᵀx` for all `x` (`c₁ > 0`) and
  `tr((WₙWₙᵀ - I)²) ≤ C'` (`AsymptoticStats.mutContig_multivariateGaussian_of_quad`);
* the `W`-invariant `c1`: with `Sₙ = WₙWₙᵀ` and `Bₙₐ = WₙD'ₙₐWₙᵀ`, `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0`
  (`LK.trace_mul_eq_of_whitening`, `AsymptoticStats.tendsto_trace_mul_sub_of_frobenius`).

**The score conditions are already invariant.** Conjuncts 2 and 5 use `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` (`htrM`) and
`tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹)` (`hshift`). Under `W ↦ WO`, `D' ↦ OᵀD'O`: `(WO)⁻¹ = OᵀW⁻¹`, `(WO)⁻ᵀ = W⁻ᵀO`, so
`(WO)⁻ᵀ(OᵀD'O)(WO)⁻¹ = W⁻ᵀ(OOᵀ)D'(OOᵀ)W⁻¹ = W⁻ᵀD'W⁻¹` (indeed `W⁻ᵀD'ₐW⁻¹ = S⁻¹BₐS⁻¹`), and
`tr(OᵀD'O) = tr D'`. Hence `htrM` and `hshift` are kept unchanged. The spectral and trace conditions on `WWᵀ` are
invariant as well.

## Main results

* `tendsto_gInfo_sub_inv`: `gInfo D' n a b - gInfo D n a b → 0` from `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0`,
  `tr(Dₐ²) ≤ C` (generic, `W` invertible);
* Part 2: `P2Model.IsGaussianAt.p2MutContig_of_eigen` (conjunct 3), `P2Model.IsGaussianAt.tendstoInMeasure_score_sub_of_eigen`
  (conjunct 5), `P2Model.IsGaussianAt.tendsto_Γn_sub_inv` (conjunct 1, `W`-invariant), the bundle
  `P2Model.GaussianCAtEigen` and `p2LkMain_c_of_gaussian_eigen`;
* Part 3: `P3Model.IsGaussianAt.mutContig_whitened_of_eigen`, `P3Model.IsGaussianAt.mutContig_of_eigen` (conjunct 3),
  `P3Model.IsGaussianAt.score_sub_tendstoInMeasure_of_eigen` (conjunct 5), `P3Model.IsGaussianAt.info_sub_tendsto_inv`
  (conjunct 1, `W`-invariant), the bundles `P3Model.GaussianAtCondsEigen`, `P3Model.GaussianNearEigen`,
  `P3Model.GaussianNearEigen.score_sub` and `p3LkMain_c_of_gaussian_eigen`.
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory AsymptoticStats
open scoped Matrix.Norms.L2Operator

/-! ### Generic `W`-invariant continuity of the information -/

/-- **`W`-invariant continuity of `gInfo`**: if `Wₙ` is invertible, `D` is symmetric with `tr(Dₐ²) ≤ C`,
`Sₙ = WₙWₙᵀ`, `Bₙₐ = WₙD'ₙₐWₙᵀ` and `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` for every `a`, then
`gInfo D' n a b - gInfo D n a b → 0`. -/
theorem tendsto_gInfo_sub_inv {m : ℕ → ℕ} {q : ℕ} {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : ∀ n, IsUnit (W n).det)
    (hD : ∀ n a, (D n a)ᵀ = D n a) (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (hS : ∀ n, W n * (W n)ᵀ = S n)
    (hB : ∀ n a, W n * D' n a * (W n)ᵀ = B n a)
    (hΔ : ∀ a, Tendsto (fun n => (((S n)⁻¹ * B n a - D n a)ᵀ * ((S n)⁻¹ * B n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (a b : Fin q) :
    Tendsto (fun n => gInfo D' n a b - gInfo D n a b) atTop (𝓝 0) := by
  have hC' : ∃ C, ∀ n a, ((D n a)ᵀ * D n a).trace ≤ C := by
    obtain ⟨C, hC⟩ := hC
    exact ⟨C, fun n a => by rw [hD]; exact hC n a⟩
  have h := (tendsto_trace_mul_sub_of_frobenius (A := fun n a => (S n)⁻¹ * B n a) hΔ hC' a b).div_const 2
  rw [zero_div] at h
  refine h.congr fun n => ?_
  rw [gInfo_apply, gInfo_apply, LK.trace_mul_eq_of_whitening (hW n) (hS n) (hB n a) (hB n b)]
  ring

/-- `WWᵀ` is symmetric. -/
lemma transpose_mul_transpose_self {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) : (W * Wᵀ)ᵀ = W * Wᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### Part 2 -/

namespace P2Model.IsGaussianAt

variable {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))} {η : P2Vec r}
  {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **(c1), `W`-invariant form**: if `M` is whitened Gaussian at `η₀` (`tr(Dₐ²) ≤ C`) and Gaussian at `η`, and with
`Sₙ = WₙWₙᵀ`, `Bₙₐ = WₙD'ₙₐWₙᵀ`, `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0`, then `Γₙ(η) - Γₙ(η₀) → 0`. -/
theorem tendsto_Γn_sub_inv (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hS : ∀ n, W n * (W n)ᵀ = S n) (hB : ∀ n a, W n * D' n a * (W n)ᵀ = B n a)
    (hΔ : ∀ a, Tendsto (fun n => (((S n)⁻¹ * B n a - D n a)ᵀ * ((S n)⁻¹ * B n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) :
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.sub_apply, hY.Γ_eq, hG.Γ_eq, Matrix.zero_apply]
  exact tendsto_gInfo_sub_inv hY.W_det hG.D_symm S B hS hB hΔ hC i j

/-- **(c3) Mutual contiguity under the spectral condition**: as `p2MutContig`, with `‖WₙWₙᵀ - 1‖ ≤ ½` replaced by
`c₁ > 0` and, eventually, `c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x ≤ C₁ xᵀx` for all `x`; still `tr((WₙWₙᵀ - 1)²) ≤ C` eventually. -/
theorem p2MutContig_of_eigen (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)) (hg : ∀ n, Measurable (g n))
    (hdata0 : ∀ n, M.data n =ᵐ[M.QM M.η0] fun ω => g n (z n ω))
    (hdata : ∀ n, M.data n =ᵐ[M.QM η] fun ω => g n (z n ω))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) := by
  have hc := mutContig_multivariateGaussian_of_quad (fun n => W n * (W n)ᵀ)
    (fun n => transpose_mul_transpose_self (W n)) hc₁ hspec htr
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

/-- **(c4, second part) under the spectral condition**: as `tendstoInMeasure_score_sub`, with the contiguity
condition `‖WₙWₙᵀ - 1‖ ≤ ½` replaced by the spectral condition of `p2MutContig_of_eigen`. The score conditions `htrM`,
`hshift` are unchanged (they are invariant under `W ↦ WO`, `D' ↦ OᵀD'O`). -/
theorem tendstoInMeasure_score_sub_of_eigen (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z η W E' D')
    (hZη : ∀ n, M.Z n M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 (gScore D n (z n ω)))
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have h := convP_norm_gScore_sub (q := q) hG.D_symm hY.D_symm htrM hshift
  have hc := mutContig_multivariateGaussian_of_quad (fun n => W n * (W n)ᵀ)
    (fun n => transpose_mul_transpose_self (W n)) hc₁ hspec htr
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

/-- **The Gaussian conditions of `P2LkMain.c` at `η`, spectral and `W`-invariant form**: as `P2Model.GaussianCAt`, with
* the contiguity condition `‖WₙWₙᵀ - 1‖ ≤ ½` replaced by `hspec`: for some `c₁ > 0`, `C₁`, eventually
  `c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x ≤ C₁ xᵀx` for all `x` (`tr((WₙWₙᵀ - 1)²) ≤ C` is kept);
* the information condition `tr((D'ₐ - Dₐ)²) → 0` replaced by its `W`-invariant form `hΔinv`: there are matrices
  `Sₙ`, `Bₙₐ` with `Sₙ = WₙWₙᵀ`, `Bₙₐ = WₙD'ₙₐWₙᵀ` and `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` (existential fields, since
  a `Prop`-valued structure cannot carry data).

The score conditions `htrM`, `hshift` are unchanged; they are already invariant under `W ↦ WO`, `D' ↦ OᵀD'O`. -/
structure P2Model.GaussianCAtEigen {q r : ℕ} (M : P2Model q r) {m : ℕ → ℕ}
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
  /-- information condition, `W`-invariant form: for `Sₙ = WₙWₙᵀ` (covariance of the data under `P_{ϑ₀,η}`) and
  `Bₙₐ = WₙD'ₙₐWₙᵀ` (covariance derivatives), `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` -/
  hΔinv : ∃ (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ),
    (∀ n, W n * (W n)ᵀ = S n) ∧ (∀ n a, W n * D' n a * (W n)ᵀ = B n a) ∧
    ∀ a, Tendsto (fun n => (((S n)⁻¹ * B n a - D n a)ᵀ * ((S n)⁻¹ * B n a - D n a)).trace) atTop (𝓝 0)
  /-- contiguity condition: for some `c₁ > 0` and `C₁`, eventually the spectrum of `WₙWₙᵀ` lies in `[c₁, C₁]` -/
  hspec : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
    c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)
  /-- contiguity condition: trace -/
  htrF : ∃ C, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C
  /-- score condition: traces -/
  htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
    (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0)
  /-- score condition: shifts -/
  hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)

/-- **`P2LkMain.c` for Gaussian models, spectral and `W`-invariant form**: as `p2LkMain_c_of_gaussian`, with the
conditions `GaussianCAt` replaced by `GaussianCAtEigen` (spectral contiguity condition, `W`-invariant information
condition). Same six conclusions for every `η` with `M.HypC nobs η`. -/
theorem p2LkMain_c_of_gaussian_eigen {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (nobs : ℕ → ℝ)
    (W : P2Vec r → ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : P2Vec r → ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : P2Vec r → ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hη : ∀ η, M.HypC nobs η → M.GaussianCAtEigen z D η (W η) (E' η) (D' η))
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
    obtain ⟨c₁, C₁, hc₁, hspec⟩ := h.hspec
    exact h.gauss.tendstoInMeasure_score_sub_of_eigen hG h.Z0_eq h.htrM h.hshift hc₁ hspec hCf
  intro η hH
  have h := hη η hH
  obtain ⟨g, hg, hd0, hd⟩ := h.data
  obtain ⟨Cf, hCf⟩ := h.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := h.hspec
  obtain ⟨S, B, hS, hB, hΔ⟩ := h.hΔinv
  refine ⟨h.gauss.tendsto_Γn_sub_inv hG S B hS hB hΔ hC,
    h.gauss.tendstoInMeasure_score_sub_base hG h.Z_eq0 h.htrM h.hshift,
    h.gauss.p2MutContig_of_eigen hG g hg hd0 hd hc₁ hspec hCf,
    h.gauss.lan h.h1 h.h2 h.hC h.hnormD, c5 η hH, ?_⟩
  intro ηs hHs T hT
  obtain ⟨c, C, hc, hev, -⟩ := hH.1.2.2.1
  exact M.expand_transfer (hcont η ηs hH hHs) (c5 ηs hHs) (c5 η hH) (inv_nonneg.2 hc.le)
    (hev.mono fun n hn v => P2_inv_bound hc hn v) hT

/-! ### Part 3 -/

namespace P3Model.IsGaussianAt

variable {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)} {η : P3Vec r}
  {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- Mutual contiguity of `N(0, I)` and `N(0, WₙWₙᵀ)` under the spectral condition: `c₁ > 0`, eventually
`c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x ≤ C₁ xᵀx` for all `x`, and `tr((WₙWₙᵀ - 1)²) ≤ C` eventually. -/
lemma mutContig_whitened_of_eigen {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    MutContig (Ω := fun n => EuclideanSpace ℝ (Fin (m n))) (fun _ => multivariateGaussian 0 1)
      (fun n => multivariateGaussian 0 (W n * (W n)ᵀ)) :=
  mutContig_multivariateGaussian_of_quad (fun n => W n * (W n)ᵀ)
    (fun n => transpose_mul_transpose_self (W n)) hc₁ hspec htr

/-- **Mutual contiguity under the spectral condition** (conjunct 3 of `P3LkMain.c`): as `mutContig`, with
`‖WₙWₙᵀ - 1‖ ≤ ½` replaced by `c₁ > 0` and, eventually, `c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x ≤ C₁ xᵀx` for all `x`. -/
theorem mutContig_of_eigen (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) := by
  have h := mutContig_whitened_of_eigen hc₁ hspec htr
  have e : (fun n => M.Pn n 0 η) = fun n => (multivariateGaussian 0 (W n * (W n)ᵀ)).map (g n) :=
    funext hY.pn_eq
  have e0 : (fun n => M.Pn n 0 M.η0) = fun n => (multivariateGaussian 0 1).map (g n) :=
    funext (hY.pn_eq0 hG)
  rw [e, e0]
  exact ⟨p3Contig_map h.2 hY.g_meas, p3Contig_map h.1 hY.g_meas⟩

/-- **Continuity of the information, `W`-invariant form** (conjunct 1 of `P3LkMain.c`): with `Sₙ = WₙWₙᵀ`,
`Bₙₐ = WₙD'ₙₐWₙᵀ`, `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` and `tr(Dₐ²) ≤ C`, `Γₙ(η) - Γₙ(η₀) → 0`. -/
theorem info_sub_tendsto_inv (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hS : ∀ n, W n * (W n)ᵀ = S n) (hB : ∀ n a, W n * D' n a * (W n)ᵀ = B n a)
    (hΔ : ∀ a, Tendsto (fun n => (((S n)⁻¹ * B n a - D n a)ᵀ * ((S n)⁻¹ * B n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) :
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [Matrix.sub_apply, hY.Γ_eq, hG.Γ_eq, Matrix.zero_apply]
  exact tendsto_gInfo_sub_inv hY.W_det hG.D_symm S B hS hB hΔ hC i j

/-- **Continuity of the score under `P_{ϑ₀,η}`, spectral form** (conjunct 5 of `P3LkMain.c`): as
`score_sub_tendstoInMeasure`, with the contiguity condition replaced by that of `mutContig_whitened_of_eigen`. The
score conditions `htrM`, `hshift` are unchanged (invariant under `W ↦ WO`, `D' ↦ OᵀD'O`). -/
theorem score_sub_tendstoInMeasure_of_eigen (hG : M.IsGaussian z E D) (hY : M.IsGaussianAt z D g η W E' D')
    (htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0))
    (hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) {C : ℝ}
    (htr : ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C) :
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_convP_norm]
  have h := (convP_scoreDiff hG hY htrM hshift).of_contig (mutContig_whitened_of_eigen hc₁ hspec htr).1
  have hP : (fun n => (M.QM η).map (z n)) = fun n => multivariateGaussian 0 (W n * (W n)ᵀ) := by
    funext n
    rw [hY.law, map_multivariateGaussian _ _ PosSemidef.one, Matrix.mul_one]
  rw [← hP] at h
  refine (convP_comp_of_map (M.QM η) hY.z_meas h).congr_abs (Eventually.of_forall fun n => ?_)
  filter_upwards [hY.Z_eq n, hY.Z0_eq n] with ω h1 h2
  rw [h1, h2]

end P3Model.IsGaussianAt

/-- **Explicit matrix conditions at `η`, spectral and `W`-invariant form**: as `P3Model.GaussianAtConds`, with
* `‖WₙWₙᵀ - 1‖ ≤ ½` replaced by `hspec`: for some `c₁ > 0`, `C₁`, eventually `c₁ xᵀx ≤ xᵀ(WₙWₙᵀ)x ≤ C₁ xᵀx` for
  all `x` (`tr((WₙWₙᵀ - 1)²) ≤ CF` is kept);
* `tr((D'ₐ - Dₐ)²) → 0` replaced by `hΔinv`: there are matrices `Sₙ = WₙWₙᵀ`, `Bₙₐ = WₙD'ₙₐWₙᵀ` with
  `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` (existential fields, since a `Prop`-valued structure cannot carry data).

The score conditions `htrM`, `hshift` are unchanged (invariant under `W ↦ WO`, `D' ↦ OᵀD'O`). -/
structure P3Model.GaussianAtCondsEigen {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}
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
  /-- contiguity condition: for some `c₁ > 0` and `C₁`, eventually the spectrum of `WₙWₙᵀ` lies in `[c₁, C₁]` -/
  hspec : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
    c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)
  /-- `tr((WₙWₙᵀ - 1)²)` is eventually bounded -/
  htrF : ∃ C, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C
  /-- information condition, `W`-invariant form: for `Sₙ = WₙWₙᵀ` (covariance of the data under `P_{ϑ₀,η}`) and
  `Bₙₐ = WₙD'ₙₐWₙᵀ` (covariance derivatives), `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` -/
  hΔinv : ∃ (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ),
    (∀ n, W n * (W n)ᵀ = S n) ∧ (∀ n a, W n * D' n a * (W n)ᵀ = B n a) ∧
    ∀ a, Tendsto (fun n => (((S n)⁻¹ * B n a - D n a)ᵀ * ((S n)⁻¹ * B n a - D n a)).trace) atTop (𝓝 0)
  /-- `tr(Mₙₐ²) → 0` for `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` -/
  htrM : ∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
    (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0)
  /-- `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0` -/
  hshift : ∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)

/-- `M` satisfies the spectral, `W`-invariant Gaussian conditions at `η` for some data map, whitening and matrices. -/
def P3Model.GaussianNearEigen {q r : ℕ} (M : P3Model q r) {m : ℕ → ℕ}
    (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))) (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (η : P3Vec r) : Prop :=
  ∃ (g : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (M.N n) → ℝ)) (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ), M.GaussianAtCondsEigen z D g η W E' D'

/-- Under the spectral Gaussian conditions at `η`, `Zₙ(η) - Zₙ(η₀) → 0` in `P_{ϑ₀,η}`-probability. -/
lemma P3Model.GaussianNearEigen.score_sub {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))} {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hG : M.IsGaussian z E D) {η : P3Vec r}
    (h : M.GaussianNearEigen z D η) :
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  obtain ⟨g, W, E', D', hc⟩ := h
  obtain ⟨C, hC⟩ := hc.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hc.hspec
  exact hc.toIsGaussianAt.score_sub_tendstoInMeasure_of_eigen hG hc.htrM hc.hshift hc₁ hspec hC

/-- **`P3LkMain.c` for Gaussian models, spectral and `W`-invariant form**: as `p3LkMain_c_of_gaussian`, with
`GaussianNear z D η` replaced by `GaussianNearEigen z D η` (spectral contiguity condition, `W`-invariant information
condition). Same six conclusions for every `η` with `HypC nobs η`. -/
theorem p3LkMain_c_of_gaussian_eigen {q r : ℕ} {M : P3Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (nobs : ℕ → ℝ)
    (hnear : ∀ η, M.HypC nobs η → M.GaussianNearEigen z D η)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → M.Expand T η) := by
  intro η hη
  obtain ⟨g, W, E', D', hc⟩ := hnear η hη
  obtain ⟨CF, hCF⟩ := hc.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hc.hspec
  obtain ⟨S, B, hS, hB, hΔ⟩ := hc.hΔinv
  have hY := hc.toIsGaussianAt
  refine ⟨hY.info_sub_tendsto_inv hG S B hS hB hΔ hC,
    hY.score_sub_tendstoInMeasure_base hG hc.htrM hc.hshift,
    hY.mutContig_of_eigen hG hc₁ hspec hCF, hY.lan hc.h1 hc.h2 hc.hC hc.hnormD,
    (hnear η hη).score_sub hG, fun ηs hηs T hT => ?_⟩
  obtain ⟨c0, C0, hc0, hev, -⟩ := hη.1.2.2.1
  exact M.expand_transfer (contig_const_of_absolutelyContinuous (hac η ηs hη hηs))
    ((hnear ηs hηs).score_sub hG) ((hnear η hη).score_sub hG) (inv_nonneg.2 hc0.le)
    (hev.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) T hT

end GaussianLean.Skeleton
