import MLEJets.Bridge.GridCentNuisCondU_51j
import MLEJets.Bridge.P3CentNuisOneStep

/-!
# G1' groundwork: `P3CentNuisOneStep` (`centNuis_unif_paper`) on the UNCLIPPED model

Re-run on `centNuisCovU` of `P3CentNuisOneStep.lean`, names suffixed `U`.

No `sorry`, no `axiom`.
-/


namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnOne

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

lemma centNuis_Sig_eta0U (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.η0 =
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.toCovData.Sig n u
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.toCovData.η0 := by
  change P3FoldCov.Sig (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) n u η0 =
    P3FoldCov.Sig (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov n u
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0
  unfold P3FoldCov.Sig
  rw [show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 =
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n u
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 from
    funext (cnF_eta0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u)]
  rfl

/-- **`thm:lk-main`(b) at every `η* ∈ H`, centred model with nuisance** (unknown smoothness, Assumption H): under `P₀`,
the uniform score expansion at `η*` (`sup_{|u|≤T}|Δ∇ℓ(u,η*) - Z(η₀) + Γₙ(η₀)u| → 0`) and
`sup_{|u|≤T}|ΔI(u,η*)Δ - Γₙ(η₀)| → 0`, with the (c)-conditions at `η*` derived (`centNuis_condsU`). -/
theorem centNuis_unif_paperU {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    {es : P3Vec r} (hes : es ∈ H) :
    let P := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A
    AsymptoticStats.UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) es ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif es := by
  intro P
  set D := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  obtain ⟨-, hcond⟩ := centNuis_condsU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES A
  obtain ⟨hη, hc1m, -⟩ := hcond es hes
  have hcm := D.isCovModel_toModel A
  have hc1 : ∀ i j, Tendsto (fun n => hcm.cov.info n es i j - hcm.cov.info n hcm.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => by
      have h2 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc1m i) j
      simp only [Matrix.zero_apply] at h2
      refine h2.congr fun n => ?_
      rw [Matrix.sub_apply, hcm.Γn_eq_info, hcm.Γn_eq_info]; rfl
  exact centNuis_unif_atU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES es A hη hc1

end cnOne

end MLEJets.Bridge
