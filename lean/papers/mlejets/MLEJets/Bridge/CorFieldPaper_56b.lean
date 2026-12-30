import MLEJets.Bridge.NuisModel_56b
import MLEJets.Bridge.ThmGdmlePaper_55e

/-!
# `cor:field` (the field on `D` and the estimated nuisance), the whole corollary

Paper: `supp/part1.tex` l.227-233. Clause map of **`P1ScoreLocal'.cor_field_paper_56b`** (model of `thm:main1`(b):
`P : P1ScoreLocal'` = `ass:ellip`, `ass:score`(a); any design of `Kₙ → ∞` distinct points of a bounded `D`;
`ass:info`; the points become dense in `D`):
* (1) first sentence, under `ass:info` only, `H ∋ η₀` any compact set of nuisance values:
  - `Zₙ(η₀)` is asymptotically independent of every bounded functional of the field on `D` (`P1FieldIndep`);
  - along every subsequence with `Γₙ → Γ` (then `Γ ≻ 0`, proved): `(Zₙ(η₀), Lₙ(η₁), …, Lₙ(η_k))` converges jointly to
    `(Z, L(η₁), …, L(η_k))`, `Z ~ N(0,Γ)` independent of the field; the experiments `(P_{ϑ₀+Δₙu,η})` converge to
    `(N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_D)` (`ExpConv_56b`; the limit is identified by `prodLLR_density_56b`, last conjunct);
* (2) second sentence, with in addition `ass:ident` (and the `C²` clause of `ass:score`(a), `hC2`), joint maximisation
  over `Θ × H`: with a version `Lc` with continuous paths of the log-likelihood ratio of the field on `D`,
  `dist(η̂ₙ, argmax_H Lc) → 0` in probability, the set of maximisers being nonempty and compact, and
  `η̂ₙ → η̂_∞` in probability when the maximiser is a.s. unique.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric ProbabilityTheory
open MLEJets.Shared56b
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv)
open scoped ENNReal

/-- Under `ass:info`, every limit point of `Γₙ` is positive definite. -/
theorem posDef_of_eig_56b {q : ℕ} {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ} (hsym : ∀ n, (Γn n).IsSymm)
    (hlow : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, c * (x ⬝ᵥ x) ≤ quad (Γn n) x) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun i => Γn (φ i)) atTop (𝓝 Γ)) :
    Γ.PosDef := by
  obtain ⟨c, hc, hev⟩ := hlow
  have hs : Γ.IsSymm := by
    have h1 : Tendsto (fun i => (Γn (φ i))ᵀ) atTop (𝓝 Γᵀ) := (Continuous.matrix_transpose continuous_id).tendsto Γ |>.comp hΓ
    exact tendsto_nhds_unique (h1.congr fun i => hsym (φ i)) hΓ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hs) fun v hv => ?_
  have hq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => quad M v := by unfold quad; fun_prop
  have h1 : c * (v ⬝ᵥ v) ≤ quad Γ v := ge_of_tendsto ((hq.tendsto Γ).comp hΓ) ((hφ.eventually hev).mono fun i h => h v)
  have h2 : 0 < v ⬝ᵥ v := by
    have h3 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact h3.lt_of_ne' fun h => hv (dotProduct_self_eq_zero.1 h)
  have h4 : 0 < c * (v ⬝ᵥ v) := mul_pos hc h2
  simpa [quad] using h4.trans_le h1

namespace P1ScoreLocal'

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`cor:field`**; clause map in the module docstring. `Θ` is the parameter box of `ass:ident` (compact, convex, `ϑ₀` in
its interior, inside `U`), used in (2) only; `R` names the model (`H ⊆ B(η₀,R)`). -/
theorem cor_field_paper_56b (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {R : ℝ} (hR : 0 < R)
    {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → Ed} (hx : ∀ n, Function.Injective (x n)) {Dset : Set Ed}
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop)
    (hγd : ∀ a, 2 * P.γ a ≤ d) (hdense : ∀ y ∈ Dset, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ j, dist (x n j) y < ε) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe K x hx Θ Dset (P1ScoreFamily.fieldO Pe K x hx Dset)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    InfoAss M →
    -- (1) independence and convergence of the experiments
    (∀ H : Set N, IsCompact H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ ball P.η0 R →
      P1FieldIndep Pe.μ0 M.E x Dset ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Γ : Matrix (Fin q) (Fin q) ℝ,
        Tendsto (fun i => M.E.Γ (φ i) M.E.η₀) atTop (𝓝 Γ) →
        Γ.PosDef ∧
        (∀ (k : ℕ) (ηs : Fin k → N), (∀ j, ηs j ∈ H) →
          TendstoInDistribution
            (fun i y => scoreLikVec (M.E.Z (φ i) M.E.η₀ (fieldData x (φ i) y))
              (fun j => M.E.L (φ i) 0 (ηs j) (fieldData x (φ i) y)))
            atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik Pe.μ0 Dset (Pe.Qf (ηs j)) p.1))
            (fun _ => gaussianField Pe.μ0) ((gaussianField Pe.μ0).prod (multivariateGaussian 0 Γ))) ∧
        ExpConv_56b Pe.μ0 M.E x Dset Pe.Qf H (fun _ _ => 1) φ Γ ∧
        ∀ (u : Fin q → ℝ), ∀ η ∈ H, ∀ A : Set (Ed → ℝ), MeasurableSet[GaussianLean.fieldSigma Dset] A →
          ∀ B : Set (EuclideanSpace ℝ (Fin q)), MeasurableSet B →
          (Pe.Qf η).prod (multivariateGaussian (WithLp.toLp 2 u) Γ⁻¹) (A ×ˢ B) =
            ∫⁻ p in A ×ˢ B, ENNReal.ofReal (Real.exp (prodLLR_56b Γ u (fieldLogLik Pe.μ0 Dset (Pe.Qf η)) p))
              ∂((gaussianField Pe.μ0).prod (multivariateGaussian 0 Γ⁻¹))) ∧
    -- (2) the nuisance estimated jointly
    (P.ScoreC2 → ∀ H : Set N, IdentAss M H → H ⊆ P.H' → H ⊆ ball P.η0 R → (interior H).Nonempty ∨ H.Subsingleton →
      ∃ Lc : N → (Ed → ℝ) → ℝ,
        (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] fieldLogLik Pe.μ0 Dset (Pe.Qf η)) ∧ MLEJets.FieldRegular Lc H ∧
        (∀ y, (AsymptoticStats.argmaxSet Lc H y).Nonempty ∧ IsCompact (AsymptoticStats.argmaxSet Lc H y)) ∧
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
          MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S →
          (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
            {y | ε ≤ infDist (S n (fieldData x n y)).2 (AsymptoticStats.argmaxSet Lc H y)}) atTop (𝓝 0)) ∧
          ∀ einf : (Ed → ℝ) → N, (∀ᵐ y ∂(gaussianField Pe.μ0), AsymptoticStats.argmaxSet Lc H y = {einf y}) →
            TendstoInMeasure (gaussianField Pe.μ0) (fun n y => (S n (fieldData x n y)).2) atTop einf) := by
  intro Pe M hinfo
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hHo : IsOpen Pe.H' := P.H'_open.inter isOpen_ball
  have hDense : M.Dense := hdense
  refine ⟨fun H hHc hη₀ hH hHR => ?_, fun hC2 H hid hH hHR hHi => ?_⟩
  · have hH' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
    obtain ⟨hind, hsub⟩ := Pe.fieldSub_56b hx hHo hD hxD hK hΘ hΘU' hKt hγd hinfo hDense hHc hη₀ hH'
    refine ⟨hind, fun φ hφ Γ hΓn => ?_⟩
    have hΓ : Γ.PosDef := posDef_of_eig_56b (fun n => by
      have h := (CovData.info_posSemidef ((Pe.cov K x (Pe.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
        (Pe.DrE (Pe.Δn K x hx))) n Pe.η0).isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h) hinfo.2.1 hφ.tendsto_atTop hΓn
    obtain ⟨h1, h2⟩ := hsub φ hφ Γ hΓ hΓn
    refine ⟨hΓ, h1, h2, fun u η hη A hA B hB => ?_⟩
    have := Pe.Qf_prob η
    exact prodLLR_density_56b hΓ u (Pe.Qf η) (Pe.fieldEquiv hD (hH' hη)) hA hB
  · have hH' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
    have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
    have hΓ : GammaLink M := fun n => Pe.info_scale K x hx (Pe.Δn K x hx) n Pe.η0
    have hnorm : Norming M := info_norming M hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
      (Pe.Jm_tendsto hKt hγd) hinfo
    have hV := Pe.verifyLemma_model hx (O := Pe.fieldO K x hx Dset) (trE2 := Pe.trG K x hx)
      (kl₁ := Pe.klG K x hx) (kl₂ := Pe.klM' K x hx) hD hxD hK hΘ hΘU'
    have hKL := P1ScoreFamily.klComparable_model Pe K x hx Θ Dset (Pe.fieldO K x hx Dset)
    have hAll := allHyp_of_verify M hV hKL hid hH' subset_rfl hid.2.1.isClosed ⟨_, hid.2.2.2.1⟩ Pe.ellipP
      Pe.scoreP hnorm
    obtain ⟨Lc, hver, hreg, -, hconcl⟩ := Pe.fieldJoint_model_55e hx hJ hD hxD hK hΘ hΘU' hKt hγd hinfo hAll hDense
      (fun η hη => Pe.fieldEquiv hD (hH' hη)) hHi
    refine ⟨Lc, hver, hreg, fun y => ?_, fun S hS => ?_⟩
    · obtain ⟨η₁, hη₁, hmax⟩ := hid.2.1.exists_isMaxOn ⟨_, hid.2.2.2.1⟩ (hreg.2 y)
      have heq : AsymptoticStats.argmaxSet Lc H y = H ∩ (fun η => Lc η y) ⁻¹' Set.Ici (Lc η₁ y) := by
        ext η
        simp only [AsymptoticStats.argmaxSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Ici]
        constructor
        · rintro ⟨hη, hle⟩; exact ⟨hη, hle η₁ hη₁⟩
        · rintro ⟨hη, hle⟩; exact ⟨hη, fun η' hη' => (isMaxOn_iff.1 hmax η' hη').trans hle⟩
      refine ⟨⟨η₁, hη₁, fun η' hη' => isMaxOn_iff.1 hmax η' hη'⟩, ?_⟩
      rw [heq]
      exact hid.2.1.of_isClosed_subset ((hreg.2 y).preimage_isClosed_of_isClosed hid.2.1.isClosed isClosed_Ici)
        Set.inter_subset_left
    · obtain ⟨-, h3⟩ := hconcl H hAll S hS
      refine ⟨h3, fun einf hae => tendstoInMeasure_iff_dist.2 fun ε hε => ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3 ε hε) (fun _ => bot_le)
        fun n => measure_mono_ae ?_
      filter_upwards [hae] with y hy hmem
      show ε ≤ infDist _ _
      rw [hy, infDist_singleton]
      exact hmem

end P1ScoreLocal'

end MLEJets.Bridge

#print axioms MLEJets.Bridge.P1ScoreLocal'.cor_field_paper_56b
