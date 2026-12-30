import MLEJets.Bridge.P1BvmF2

/-!
# Part 1, `L²` route: Bernstein–von Mises for **any closed nonempty `H₁ ⊆ H`**

`thm_bvm_paper_F2` (and `bvm_model`, `thm_bvm_paper_F`) state `BvMAt` for the nuisance prior on `H₁ ∈ {{η*}, H}`.
The proof (`allHyp_of_verify`, `bvmAt_of_cov`) only uses that `H₁ ⊆ H` is closed and nonempty, exactly as for the
MLE (`GenmleSubL2`). `thm:semipar`(c) needs `H₁ = H × {0}`, which does not contain the truth `(η₀,1)`.

* `P1ScoreFamily.bvm_sub_model`: `bvm_model` with `H₁` any closed nonempty subset of `H`;
* `thm_bvm_sub_paper_F`, **`thm_bvm_sub_paper_F2`**: the same for `P : P1ScoreLocal'` with the paper's `Θ`
  (`thm_bvm_paper_F2` with general `H₁`, no named inputs).

Proofs are those of `bvm_model`, `thm_bvm_paper_F`, `thm_bvm_paper_F2` with the case split on `H₁` replaced by the
hypotheses. No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix

set_option linter.unusedSectionVars false

section P1

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`thm:bvm` (full likelihood) for the model of a family, any closed nonempty `H₁ ⊆ H`** (`bvm_model` with the
nuisance prior on `H₁`). -/
theorem bvm_sub_model [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    (hsig : SigC1Hyp (𝓜g).E (𝓜g).R
      ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))))
    (htail : LkTailHS (𝓜g).E (𝓜g).R
      ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx))))
    {H : Set N} (hid : IdentAss (𝓜g) H) (hH : H ⊆ P.H') :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → BvMAt (𝓜g).E (𝓜g).Uθ H₁ := by
  intro H₁ hsub1 hcl hne
  have hJ : ∀ a, Tendsto (fun n => (𝓜g).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜g) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜g).Δ n a = 1 / √((𝓜g).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜g).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜g) hΓ hΔ hpsd hJ hinfo
  have hV := P.verifyLemma_model hx (O := O) (trE2 := P.trG K x hx) (kl₁ := P.klG K x hx)
    (kl₂ := P.klM' K x hx) hD hxD hK hΘ hΘU
  have hKL := P.klComparable_model K x hx Θ Dset O
  have hAll := allHyp_of_verify (𝓜g) hV hKL hid hH hsub1 hcl hne P.ellipP P.scoreP hnorm
  have hX := CovData.isCovExper_toExper
    ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE (P.Δn K x hx)))
  exact bvmAt_of_cov hX hAll (lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_sigC1Hyp hX hsig))
    (lkD2_of_cov_far hX (P.lkKLMat_model K x hx hD hxD) (lkFarChaos_of_lkTailHS htail))
    (lkNuisBdd_of_klZero_tailHS hX (P.klZero_model hx hD hxD) htail)

end P1ScoreFamily

section BvmSubF

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- `thm_bvm_paper_F` with any closed nonempty `H₁ ⊆ H` (kept inputs `SigC1Hyp`, `LkTailHS`). -/
theorem thm_bvm_sub_paper_F (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N] [MeasurableSpace N]
    [BorelSpace N] (hinfo : InfoAss (𝓜))
    (hsig : SigC1Hyp (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    (htail : LkTailHS (𝓜).E (𝓜).R (((Pe).cov K x (𝓜).Δ).toCovData hx
      (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ)))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → BvMAt (𝓜).E (𝓜).Uθ H₁ :=
  P1ScoreFamily.bvm_sub_model (Pe) hx hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hsig htail hid
    (fun η hη => ⟨hH hη, hHR hη⟩)

/-- **`thm:bvm` / `prop:bvm` (full likelihood, fixed design) from the paper's assumptions only, nuisance prior on any
closed nonempty `H₁ ⊆ H`** (`thm_bvm_paper_F2` with general `H₁`; no named inputs). -/
theorem thm_bvm_sub_paper_F2 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) :
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → BvMAt (𝓜).E (𝓜).Uθ H₁ := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  exact thm_bvm_sub_paper_F P hR hx hΘc hΘcv hΘU hΘ hD hxD hK hKt hγd hinfo
    ((Pe).sigC1Hyp_model hx hJ hD hxD hK hU hKt hγd hinfo)
    ((Pe).lkTailHS_model hx hJ hD hxD hK hU hKt hγd hinfo) hid hH hHR

end BvmSubF

end P1

end MLEJets.Bridge
