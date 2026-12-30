import MLEJets.Bridge.SemiparRowBundle_55l
import MLEJets.Bridge.SemiparGlobalLan_52e

/-!
# `thm:semipar`(a), local asymptotic normality complete in every branch

`thm:lk-main`(a) is the quadratic expansion of the log-likelihood ratio (`LANAt`) AND the normal limit of the score. The second
half was not stated in branches (i), (ii), (iii), (vi) (second reading of 55l).

* branch (i): `semipar_lan_i_55m`;
* branches (ii), (iii): `P1ScoreFamily.semipar_lan_lin_55m`, on the working family's scale, noise variance linear (proof by the second
  reader);
* branch (iv): `semipar_iv_lan_same_55k` (limit) and `semipar_iv_lan_lin_55l` (linear coordinate);
* branch (v): `semipar_grid_lan_52e` and `semipar_grid_score_52e`;
* branch (vi): `semipar_globalmle_lan_52e` and `SemiparGrid52e.HStar.semipar_globalmle_score_55m`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

namespace P1ScoreFamily
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK WithLp
variable {q r r' d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')
set_option maxHeartbeats 1000000 in
/-- The score at the base point has the normal limit in the linear experiment too (same law, `Zₙ`, `Γₙ`). -/
theorem scoreCLT_lin_55m (C : P2CovData (q + 1) r d) (h : ScoreCLT C.covData.toExper) : ScoreCLT C.linExper_55i := by
  have e : Pb C.linExper_55i C.covData.toExper.η₀ = Pb C.covData.toExper C.covData.toExper.η₀ := funext fun n =>
    congrArg (fun v => C.covData.toExper.P n v C.covData.toExper.η₀) (P1ScoreFamily.noisyLinG_zero C.Δ C.σ0sq n)
  intro t ht
  have h1 := h t ht
  rw [← e] at h1
  exact h1
/-- **`thm:semipar`(a), branches (ii), (iii)**: LAN at `f_⋆` of the `h_⋆`-model on the working family's scale `Δₙ`, noise variance
linear: the quadratic expansion and the normal limit of the score. -/
theorem semipar_lan_lin_55m (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) :
    LANAt ((P.augN A hs).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).linExper_55i
      (P.augN A hs).η0 ∧
    ScoreCLT ((P.augN A hs).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).linExper_55i := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hj := P.jetLower_55i hd hK hγd hjet
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hj)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := (hK.eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast hn
  have h0 := (P.augN A hs).noisy_gaussCond0 K x _ (P.natΔ_pos K x σ0sq) σ0sq hσ
    (P2Atoms.triv (q + 1) r' K) hU hD hxD hK1 hΔ0 hnJ hnE
  have h1 := ((P.augN A hs).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq
    hσ).gaussCond0_covData (P2Atoms.triv (q + 1) r' K) h0
  refine ⟨?_, scoreCLT_lin_55m _ (partA_of_cov (CovData.isCovExper_toExper _) h1).2.2⟩
  refine lanAt_lin_55l _ (hΔ0 _) ?_ (lanAt_of_cov_52e (CovData.isCovExper_toExper _) h1.lan h1.hnorm)
  obtain ⟨c, C, hc, hE⟩ := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hj hD hxD P.η0_mem hj
  have hc1 := P.augN_c1_raw_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hj
  refine MLEJets.NlBeta.eigBdd_of_tendsto_sub_55l
    (W := fun n => (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.info n P.η0)
    (c := c) (C := C) hc (hE.mono fun n hn u => ?_) ?_
  · have h := hn (WithLp.ofLp u)
    have e : ‖u‖ ^ 2 = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [e]; exact h
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    refine (hc1 a b).congr fun n => ?_
    have e1 := ((P.augN A hs).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData_info
      (P2Atoms.triv (q + 1) r' K) n a b
    have e2 := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData_info
      (P2Atoms.triv (q + 1) r K) n a b
    rw [noisy_info_eq] at e1 e2
    refine Eq.trans ?_ (congrArg₂ (· - ·) e1 e2).symm
    exact mul_sub _ _ _

end P1ScoreFamily

section I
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
/-- **`thm:semipar`(a), branch (i)**: LAN at `f_⋆` of the `h_⋆`-model: the quadratic expansion and the normal limit of the score. -/
theorem semipar_lan_i_55m (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    {H : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hHR : H ⊆ ball P.η0 R) (hR1 : 1 < R) (hinfo : InfoAss (𝓜)) :
    LANAt (𝓜).E (𝓜).E.η₀ ∧ ScoreCLT (𝓜).E := by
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
  exact ⟨hA.1.1, hA.1.2.2.1⟩
end SemiparF
end I

section Vi
open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats
open GaussianLean.Skeleton.LK

namespace SemiparGrid52e

namespace HStar

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

/-- **`thm:semipar`(a), branch (vi), the score**: for the augmented family (norming and limit of the working family at `η*`), under
every `(η,t)`, the truth `(η₀,1)` included: contiguity, `Zₙ(η,t) − Zₙ(η₀,0) → 0`, `Γₙ(η,t) → Γ` and `Zₙ(η,t) ⇒ N(0,Γ)`. -/
theorem semipar_globalmle_score_55m (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (A : P3Atoms (p + 2) (r + 1) N) :
    type_of% (centNuisS_ingredients (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A).2.2.2.2.2 :=
  (centNuisS_ingredients (hH.aug_AssHS hs1 hA) hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid (slice_mem hηs)
      (slice_transfer (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
        C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG)
      (slice_transfer (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
        (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
        hG2) hΓ A).2.2.2.2.2

end HStar

end SemiparGrid52e
end Vi

end MLEJets.Bridge
