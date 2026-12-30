import MLEJets.Bridge.BvmProperModel_52h
import MLEJets.Bridge.P1BvmF2
import MLEJets.Bridge.P1BvmSubL2
import MLEJets.Bridge.P1BvmRemlF2

/-!
# `thm:bvm` without noise, unconditional (no properness / first-moment premise)

The 52g bundle used `thm_bvm_paper_F2`, `thm_bvm_sub_paper_F2`, `thm_bvm_reml_paper_F2`, `thm_bvm_flat_paper_F2`,
whose conclusion `BvMLik` is conditional on the posterior being proper with a first moment. Here the same
statements (same hypotheses: the paper's) are given with the unconditional `BvMLik'`: in the model the posterior is
automatically proper with a first moment (`Θ` compact, so `Uₙ = Δₙ⁻¹(Θ - ϑ₀)` is compact once `Δₙ > 0`, which
`ass:info` gives for all large `n`; `(u,η) ↦ Lₙ(u,η)` is continuous on `Uₙ × H`; the prior density is bounded and
vanishes off `Uₙ`: `bvmLik'_of_bvmLik_ev`).

* `thm_bvm_nonoise_paper_52h` (full likelihood, nuisance prior a point mass at `η* ∈ H` or any probability on `H`),
  `thm_bvm_sub_paper_52h` (any closed nonempty `H₁ ⊆ H`), `thm_bvm_reml_paper_52h` (restricted likelihood, every
  `ξ`), `thm_bvm_flat_paper_52h` (flat prior on `ξ`, every `ξ`).
* `nonoise_extend_ell_eq_52h`: on `Θ × (H' ∩ B(η₀,R))` the extension `Pe` used to state them has the log spectral
  density of `P` (`RetData.ℓe_eq`), so on `Uₙ × H` the covariances, likelihood, score and information are those of the
  paper's family (`nonoise_extend_F_eq_52h`: the spectral densities of the model at `(u,η) ∈ Uₙ × H`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

section NoNoise

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

include hΘc in
/-- In the model: for all large `n`, `Uₙ = Δₙ⁻¹(Θ - ϑ₀)` lies in a compact set on which (jointly with `η ∈ H`)
`Σₙ(u,η)` is continuous. -/
theorem nonoise_Sig_contOn_ev_52h (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (𝓜)) {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) :
    ∀ᶠ n in atTop, ∃ Kc : Set (Fin q → ℝ), IsCompact Kc ∧ (𝓜).Uθ n ⊆ Kc ∧
      ContinuousOn (fun z : (Fin q → ℝ) × N => ((Pe).cov K x ((Pe).Δn K x hx)).Sig n z.1 z.2) (Kc ×ˢ H) := by
  obtain ⟨⟨c, hc, hdiag⟩, _, _⟩ := hinfo
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := (Pe).Jm_tendsto hKt hγd
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < (𝓜).Jm n a := by
    rw [eventually_all]; intro a; exact (hJ a).eventually_gt_atTop 0
  obtain ⟨ε, hε, hmarg⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  filter_upwards [hdiag, hJpos] with n h1 h2
  have hΔ : ∀ a, 0 < (Pe).Δn K x hx n a := by
    intro a
    have hI : 0 < (𝓜).I n a a := lt_of_lt_of_le (mul_pos hc (h2 a)) (h1 a)
    show 0 < 1 / √((𝓜).I n a a)
    positivity
  obtain ⟨Kc, hKc, hsub, hmap⟩ := (Pe).locSet_sub_compact hΔ hΘc
  refine ⟨Kc, hKc, hsub, ((Pe).continuousOn_Sig_joint K x ((Pe).Δn K x hx) n).mono ?_⟩
  rintro ⟨u, η⟩ ⟨hu, hη⟩
  exact ⟨hmarg _ (hmap u hu) _ (by simpa using hε), hH hη, hHR hη⟩

/-- **`thm:bvm` / `prop:bvm` (full likelihood, fixed design, no noise), unconditional**: hypotheses of
`thm_bvm_paper_F2` (the paper's); for the nuisance prior a point mass at `η* ∈ H` or any probability on `H`, and every
admissible prior density on `ϑ` (`BvMPrior`), the posterior of `Δₙ⁻¹(ϑ-ϑ₀)` is `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` up to
`o_P(1)` in total variation and its mean is `Γₙ⁻¹Zₙ(η₀) + o_P(1)` (`BvMLik'`, no premise on the posterior). -/
theorem thm_bvm_nonoise_paper_52h (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)),
      BvMLik' (Pb (𝓜).E (𝓜).E.η₀) (𝓜).E.L (fun n => (𝓜).E.Z n (𝓜).E.η₀) (fun n => (𝓜).E.Γ n (𝓜).E.η₀)
        (𝓜).Uθ H₁ := by
  intro H₁ hH₁
  have h := thm_bvm_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo hid hH hHR hηs H₁ hH₁
  have hsub : H₁ ⊆ H := by
    rcases hH₁ with h1 | h1
    · rw [h1]; exact singleton_subset_iff.2 hηs
    · rw [mem_singleton_iff.1 h1]
  refine bvmLik'_of_bvmLik_ev h hid.2.1 hsub ?_
  filter_upwards [nonoise_Sig_contOn_ev_52h P hR hx hΘc hΘcv hΘU hΘ hKt hγd hinfo hH hHR] with n ⟨Kc, hKc, hs, hc⟩
  exact ⟨Kc, hKc, hs, fun ω => CovData.continuousOn_logLik _ hc ω⟩

/-- **`thm:bvm` (full likelihood, no noise), nuisance prior on any closed nonempty `H₁ ⊆ H`, unconditional**
(`thm_bvm_sub_paper_F2` with `BvMLik'`). -/
theorem thm_bvm_sub_paper_52h (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
      BvMLik' (Pb (𝓜).E (𝓜).E.η₀) (𝓜).E.L (fun n => (𝓜).E.Z n (𝓜).E.η₀) (fun n => (𝓜).E.Γ n (𝓜).E.η₀)
        (𝓜).Uθ H₁ := by
  intro H₁ hsub hcl hne
  have h := thm_bvm_sub_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo hid hH hHR H₁ hsub hcl hne
  refine bvmLik'_of_bvmLik_ev h hid.2.1 hsub ?_
  filter_upwards [nonoise_Sig_contOn_ev_52h P hR hx hΘc hΘcv hΘU hΘ hKt hγd hinfo hH hHR] with n ⟨Kc, hKc, hs, hc⟩
  exact ⟨Kc, hKc, hs, fun ω => CovData.continuousOn_logLik _ hc ω⟩

/-- **`thm:bvm`, restricted-likelihood clause (no noise), unconditional** (`thm_bvm_reml_paper_F2` with
`BvMLik'`): every `ξ`, nuisance prior a point mass at `η* ∈ H` or any probability on `H`. -/
theorem thm_bvm_reml_paper_52h (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MLEJets.MeanE.MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => D.meanExt.Pξ n ξ) D.meanExt.LA
        (fun n ω => (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)) (fun n => (𝓜).E.Γ n (𝓜).E.η₀) (𝓜).Uθ H₁ := by
  intro H₁ hH₁ ξ
  have h := thm_bvm_reml_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo D hDC hid hH hHR hηs H₁ hH₁ ξ
  have hsub : H₁ ⊆ H := by
    rcases hH₁ with h1 | h1
    · rw [h1]; exact singleton_subset_iff.2 hηs
    · rw [mem_singleton_iff.1 h1]
  refine bvmLik'_of_bvmLik_ev h hid.2.1 hsub ?_
  filter_upwards [nonoise_Sig_contOn_ev_52h P hR hx hΘc hΘcv hΘU hΘ hKt hγd hinfo hH hHR] with n ⟨Kc, hKc, hs, hc⟩
  refine ⟨Kc, hKc, hs, fun ω => D.continuousOn_LA ?_ ω⟩
  rw [hDC]; exact hc

/-- **`thm:bvm`, flat prior on `ξ` (no noise), unconditional** (`thm_bvm_flat_paper_F2` with `BvMLik'`). -/
theorem thm_bvm_flat_paper_52h (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MLEJets.MeanE.MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => D.meanExt.Pξ n ξ) D.LFlat
        (fun n ω => (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)) (fun n => (𝓜).E.Γ n (𝓜).E.η₀) (𝓜).Uθ H₁ := by
  intro H₁ hH₁ ξ
  rw [D.LFlat_eq_LA]
  exact thm_bvm_reml_paper_52h P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo D hDC hid hH hHR hηs H₁ hH₁ ξ

include hΘc in
/-- **The extension is the paper's family on `Θ × (H' ∩ B(η₀,R))`** (`RetData.ℓe_eq`). -/
theorem nonoise_extend_ell_eq_52h {θ : Fin q → ℝ} (hθ : θ ∈ Θ) {η : N} (hη : η ∈ P.H')
    (hηR : η ∈ Metric.ball P.η0 R) (ω : EuclideanSpace ℝ (Fin d)) : (Pe).ℓ θ η ω = P.ℓ θ η ω := by
  obtain ⟨ε, hε, hm⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  exact P1ScoreLocal.RetData.ℓe_eq _ R hR (hm θ hθ θ (by simpa using hε)) ⟨hη, hηR⟩ ω

include hΘc in
/-- **The spectral densities of the model on `Uₙ × H` are the paper's**: for `u ∈ Uₙ = Δₙ⁻¹(Θ - ϑ₀)` and
`η ∈ H' ∩ B(η₀,R)`, `f_{ϑ₀+Δₙu,η}` of the extension is `exp ℓ` of `P` (so `Σₙ(u,η)`, `Lₙ(u,η)` are the paper's). -/
theorem nonoise_extend_F_eq_52h {n : ℕ} {u : Fin q → ℝ} (hu : u ∈ (𝓜).Uθ n) {η : N} (hη : η ∈ P.H')
    (hηR : η ∈ Metric.ball P.η0 R) (ω : EuclideanSpace ℝ (Fin d)) :
    ((Pe).cov K x ((Pe).Δn K x hx)).F n u η ω = Real.exp (P.ℓ (p3Loc P.θ0 ((Pe).Δn K x hx n) u) η ω) := by
  show Real.exp ((Pe).ℓ (p3Loc P.θ0 ((Pe).Δn K x hx n) u) η ω) = _
  congr 1
  exact nonoise_extend_ell_eq_52h P hR hΘc hΘcv hΘU hΘ (θ := p3Loc P.θ0 ((Pe).Δn K x hx n) u) hu hη hηR ω

end NoNoise

end MLEJets.Bridge
