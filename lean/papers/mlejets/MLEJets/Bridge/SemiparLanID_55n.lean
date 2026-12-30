import MLEJets.Bridge.SemiparLanIC_55n

/-! (see `VERIFICATION.md`) -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
section SemiparF
variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) (hs : HStar d P.γ') {R : ℝ}
  (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
local notation "PA" => P1ScoreLocal'.aug P hs
local notation "DR" => P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (PA)) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
local notation "Pe" => P1ScoreLocal.RetData.extend (DR) R hR
local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)
/-- **`thm:semipar`(a), branch (i)**: LAN at `f_⋆` of the `h_⋆`-model on the WORKING family's scale: the ratio of
the two scales tends to 1, the quadratic expansion and the normal limit of the score. -/
theorem semipar_lan_i_working_55n (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) (hinfo : InfoAss (𝓜)) :
    (∀ a, Tendsto (fun n => (Pe).Δat K x hx (P.η0, (0:ℝ)) n a / (Pe).Δn K x hx n a) atTop (𝓝 1)) ∧
    LANAt ((Pe).CV_55n K x hx ((Pe).Δat K x hx (P.η0, (0:ℝ)))).toExper (P.η0, (1:ℝ)) ∧
    ScoreCLT ((Pe).CV_55n K x hx ((Pe).Δat K x hx (P.η0, (0:ℝ)))).toExper := by
  have hHA := semipar_HA_sub P hs hH hHR hR1
  have hmem : ((P.η0, 1) : N × ℝ) ∈ H ×ˢ Icc (0 : ℝ) 1 := ⟨hη₀, ⟨zero_le_one, le_rfl⟩⟩
  have hHAc : IsCompact (H ×ˢ Icc (0 : ℝ) 1) ∧ Convex ℝ (H ×ˢ Icc (0 : ℝ) 1) ∧
      H ×ˢ Icc (0 : ℝ) 1 ⊆ H ×ˢ Icc (0 : ℝ) 1 ∧ H ×ˢ Icc (0 : ℝ) 1 ⊆ (Pe).H' :=
    ⟨hHc.prod isCompact_Icc, hHv.prod (convex_Icc 0 1), subset_rfl, hHA⟩
  have hΘU2 : Θ ⊆ (P1ScoreLocal'.toLocal (PA)).U := hΘU
  have hΘU' := (P1ScoreLocal'.toLocal (PA)).retΘ_margin hΘc hΘcv hΘU2 (mem_of_mem_nhds hΘ)
  have hinfo' : InfoAss (P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldOt (Pe) K x hx Dset)
    (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)) := hinfo
  have hF := (Pe).fieldThm_t hx hD hxD hK hΘ hΘU' hKt hγd hinfo'
  have hA := genlan_P1Score_model (Pe) hx hD hxD hK hΘ hΘU' hF hKt hγd hinfo' hHAc hmem
  have hm0 : ((P.η0, 0) : N × ℝ) ∈ H ×ˢ Icc (0 : ℝ) 1 := ⟨hη₀, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨c, hc, hlow⟩ := hinfo.2.1
  exact abs_ratio_lan_55n ((Pe).CV_55n K x hx) P1ScoreFamily.one ((Pe).Δn K x hx) (P.η0, (1:ℝ)) (P.η0, (0:ℝ)) (fun _ => rfl)
    ((Pe).cv_info_55n K x hx) (fun Δ n ω a => (Pe).cv_score_55n K x hx Δ n _ ω a)
    (fun Δ Δ' n u v h => (Pe).cv_Sig_55n K x hx Δ Δ' n u v _ h) (fun _ _ => rfl) hc hlow (hA.2.1 _ hm0).1 hA.1.1 hA.1.2.2.1
end SemiparF
end MLEJets.Bridge
