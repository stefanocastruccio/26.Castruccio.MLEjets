import MLEJets.Bridge.NoisyBvmPaper_52h
import MLEJets.Bridge.NoisyRemlSPaper_52b
import MLEJets.Bridge.SemiparNoisyKL_52l
import MLEJets.Bridge.NoiseLinChart_53p
import MLEJets.Bridge.SemiparNoisyWorkingScale_52l
import MLEJets.Bridge.CorRemlLaw51t
import MLEJets.Bridge.LocalTruth_53x

/-!
# `prop:reml` with measurement error, for the paper's family, KL direction and linear `σ_ε²`

The review of supplement batch C (prop:reml, defects R1–R3) found that the 52b noise clauses
`noisy_reml_{fixed,star,joint}_Sc_paper_52b`
(R1) are stated for a `P1ScoreFamily` (global differentiability, measurability, local domination, bounded `U`, `H'`);
(R2) take `ass:identeps` as a lower bound on `klM = KL(P₀ ‖ P_u)`, the reverse of the paper's `KL(P_ϑ ‖ P₀)`;
(R3) have the noise variance in the logarithmic chart `σ_ε² = σ₀²exp(Δₙ,ε uₑ/σ₀²)`, not the paper's linear
`uₑ = Δₙ,ε⁻¹(σ̂_ε² − σ₀²)` (supp/remlbvm.tex l.6–8).

Here, for `P : P1ScoreLocal' q (P2Vec r) d` (`ass:ellip` + `ass:score`(a) on `U × H'`) with the `C²` clause
`P.ScoreC2`, a compact convex `Θ ⊆ U` with `ϑ₀` interior, and `R > 0`, the 52b theorems are applied to the extension
`Pe = (retΘ …).extend R hR` (equal to `P` on `Θ × (H' ∩ B(η₀,R))`, `extend_ell_eq_52h`), exactly as the 52h
`thm:bvm` clauses (R1). `ass:identeps` is taken in the paper's direction and coordinates (R2):

  `hkl : ∃ c C₀ > 0, ∀ᶠ n, ∀ v ∈ Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²)), c‖v‖² − C₀ ≤ KL(P_{ϑ₀+Δₙv, σ₀²+Δₙ,ε vₑ, η₀} ‖ P₀)`

(the hypothesis of `noisy_bvm_lin_paper_52h`), converted by `hkl_locS_of_klFwd_lin_52l`. The conclusion is for the
paper's local estimator `noisyLinH ûₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` with `σ̂_ε²` linear (R3): the maximiser `ûₙ` over the
parameter set `Θ × H₁ × S` is the same, `noisyLinH` only re-expresses its noise coordinate
(`noisyLinH_noise_53p`: `σ₀² + Δₙ,ε (noisyLinH û)ₑ = σ̂_ε²`), and the expansion and limit law transfer by
`convP_noisyLinH_53p` / `lin_law_53p`.

* **`noisy_reml_lin_paper_53x`**: REML and profile ML, every `ξ`, nuisance fixed at any `η* ∈ H` (in particular
  `η₀`, with `H = {η₀}`) or maximised jointly over `H`, `H` any compact convex set with `η₀ ∈ H ⊆ H' ∩ B(η₀,R)`:
  `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y − Mξ) + o_P(1)` and `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.MeanE ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)}
  (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
  (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "Δε" => P1ScoreFamily.natΔ (Pe) K x σ0sq

local notation "Cε" => P1ScoreFamily.noisyCov (Pe) K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) σ0sq hσ

/-- **From the logarithmic to the paper's linear noise coordinate, with an unknown mean**: an expansion
`ûₙ = Γₙ⁻¹Zₙ(y − Mξ) + o_P(1)` under `P_ξ` gives the same expansion for `noisyLinH ûₙ` (`Δₙ,ε → 0`, `Γₙ` with
bounded eigenvalues). -/
theorem convP_lin_reml_53x {m : ℕ → ℕ} {q' : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {r₀ : ℕ} (Dm : MeanData m (q' + 1) N r₀)
    (Δ : ℕ → Fin (q' + 1) → ℝ) {s0 : ℝ} (hs0 : 0 < s0) (hΔ : ∀ n, 0 < Δ n (Fin.last q'))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q')) atTop (𝓝 0))
    (hEig : EigBdd fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) (ξ : Fin r₀ → ℝ)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin (q' + 1) → ℝ) × N}
    (hexp : AsymptoticStats.ConvP (fun n => Dm.meanExt.Pξ n ξ)
      (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
        Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)) :
    AsymptoticStats.BddP (fun n => Dm.meanExt.Pξ n ξ) (fun n ω => ‖(S n ω).1‖) ∧
    AsymptoticStats.ConvP (fun n => Dm.meanExt.Pξ n ξ)
      (fun n ω => ‖P1ScoreFamily.noisyLinH Δ s0 n (S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
        Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have e0 : (fun n => Dm.Pξ n 0) = Pb Dm.C.toExper Dm.C.toExper.η₀ := funext fun n => by
    rw [Dm.Pξ_zero]; rfl
  have hW : AsymptoticStats.BddP (fun n => Dm.meanExt.Pξ n ξ) (fun n ω =>
      ‖(Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) :=
    Dm.bddP_noise_of_zero (f := fun n y => ‖(Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
      Dm.C.toExper.Z n Dm.C.toExper.η₀ y‖) (by rw [e0]; exact bddP_inv_score_52l Dm.C hEig)
  have hS : AsymptoticStats.BddP (fun n => Dm.meanExt.Pξ n ξ) (fun n ω => ‖(S n ω).1‖) :=
    (hexp.bddP.add hW).of_abs_le fun n ω => by
      rw [abs_norm]
      refine le_trans ?_ (le_abs_self _)
      calc ‖(S n ω).1‖ = ‖((S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)) +
            (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
  have hL := convP_noisyLinH_53p Δ hs0 hΔ hΔ0 hS
  refine ⟨hS, (hL.add hexp).of_abs_le fun n ω => ?_⟩
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  calc _ = ‖(P1ScoreFamily.noisyLinH Δ s0 n (S n ω).1 - (S n ω).1) + ((S n ω).1 -
        (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
          Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`prop:reml` with measurement error, the paper's family, KL direction and local coordinates**. `P : P1ScoreLocal'` with `ass:score`(a)'s `C²` clause (`ScoreC2`); `Θ` compact convex,
`ϑ₀ ∈ int Θ`, `Θ ⊆ U`; `S` compact in `(0,∞)` with `σ₀²` interior; `ass:infoeps` at the truth (jet part,
`JetInfoLower`; implied by `InfoEpsJet`, `jetInfoLower_of_infoEpsJet`); locations in a bounded set, `Kₙ → ∞`,
`2γ_j ≤ d`, `d ≥ 1`; `ass:identeps` at `η₀` in the paper's direction `KL(P_ϑ ‖ P₀)` and linear coordinates on
`Δₙ⁻¹(Θ × S − (ϑ₀,σ₀²))`; regressors `M` (`X`, injective) and contrasts `A` spanning `ker Mᵀ`.

For every compact convex `H` with `η₀ ∈ H ⊆ H' ∩ B(η₀,R)`, every nuisance choice `H₁ = {η*}` (`η* ∈ H`; `H = {η₀}`
gives the nuisance fixed at the truth) or `H₁ = H` (maximised jointly), every mean `ξ`, REML (`LA`) and profile ML
(`Lpr`), and every maximiser `ûₙ` of the criterion over `Θ × H₁ × S`: the paper's local estimator
`noisyLinH ûₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` (`σ̂_ε²` linear) satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) − Γₙ⁻¹Zₙ(η₀)(y − Mξ) → 0` in `P_ξ`-probability,
and, if measurable, `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`. -/
theorem noisy_reml_lin_paper_53x (hC2 : P.ScoreC2) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet0 : P.JetInfoLower_53x K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (Pe).noisyLinSet (Δε) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cε).covData.Sig n (P1ScoreFamily.noisyLinG (Δε) σ0sq n v) P.η0))
        (multivariateGaussian 0 ((Cε).covData.Sig n 0 P.η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (Cε).covData X hX Ac hspan hk
    ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ Metric.ball P.η0 R →
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((Cε).K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) ((Pe).noisyLocSetS (Δε) σ0sq Θ Sσ) H₁ S →
        AsymptoticStats.ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖P1ScoreFamily.noisyLinH (Δε) σ0sq n (S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
        ((∀ n, Measurable fun ω => (S n ω).1) →
          ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
            Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
            TendstoInDistribution (fun k ω => WithLp.toLp 2 (P1ScoreFamily.noisyLinH (Δε) σ0sq (φ k) (S (φ k) ω).1))
              atTop id (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro Dm H hHc hHv hη₀ hH hHR H₁ hH₁ ξ G hG S hS
  have hjet : (Pe).JetInfoLower K x σ0sq := (P.jetInfoLower_ext_53x K x σ0sq
    (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR).2 hjet0
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  have hU : (Pe).U ∈ 𝓝 (Pe).θ0 := hJ.1.mem_nhds (Pe).θ0_mem
  have hmarg := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hHe : H ⊆ (Pe).H' := fun η hη => ⟨hH hη, hHR hη⟩
  obtain ⟨hΔ0, -, -⟩ := (Pe).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    ((Pe).hinfo_of_jetInfoLower K x σ0sq hjet)
  have hklM := (Pe).hkl_locS_of_klFwd_lin_52l K x σ0sq hσ (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ0sq) hΔ0 hmarg
    hSc hSpos hkl
  have hEig := (Pe).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD (Pe).η0_mem hjet
  -- the expansion and the law in the logarithmic chart (52b)
  have hboth : AsymptoticStats.ConvP (fun n => Dm.meanExt.Pξ n ξ)
        (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
          Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
      ((∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
    rcases hH₁ with rfl | ⟨ηs, hηs, rfl⟩
    · exact ⟨(Pe).noisy_reml_joint_Sc_paper_52b K x σ0sq hσ hJ hHc hHv hη₀ hHe hU hd hγd hK hjet hD hxD hΘ hmarg
          hSc hSpos hS0 hklM X hX Ac hspan hk ξ G hG S hS,
        fun hSm => (Pe).noisy_reml_law_joint_Sc_paper_52b K x σ0sq hσ hJ hHc hHv hη₀ hHe hU hd hγd hK hjet hD hxD
          hΘ hmarg hSc hSpos hS0 hklM X hX Ac hspan hk ξ G hG S hS hSm⟩
    · exact ⟨(Pe).noisy_reml_star_Sc_paper_52b K x σ0sq hσ hJ hHc hHv hη₀ hHe hηs hU hd hγd hK hjet hD hxD hΘ hmarg
          hSc hSpos hS0 hklM X hX Ac hspan hk ξ G hG S hS,
        fun hSm => (Pe).noisy_reml_law_star_Sc_paper_52b K x σ0sq hσ hJ hHc hHv hη₀ hHe hηs hU hd hγd hK hjet hD
          hxD hΘ hmarg hSc hSpos hS0 hklM X hX Ac hspan hk ξ G hG S hS hSm⟩
  obtain ⟨hexp, hlaw⟩ := hboth
  have hΔ0e : Tendsto (fun n => (Δε) n (Fin.last q)) atTop (𝓝 0) := hΔ0 _
  have hΔe : ∀ n, 0 < (Δε) n (Fin.last q) := fun n => P1ScoreFamily.natΔ_pos (Pe) K x σ0sq n _
  obtain ⟨hSb, hlin⟩ := convP_lin_reml_53x Dm (Δε) hσ hΔe hΔ0e hEig ξ hexp
  refine ⟨hlin, fun hSm φ Γ hφ hΓ => ?_⟩
  exact lin_law_53p (P := fun n => Dm.Pξ n ξ) (Δε) σ0sq (S := fun n ω => (S n ω).1) hSm
    (convP_noisyLinH_53p (Δε) hσ hΔe hΔ0e hSb) φ hφ Γ (hlaw hSm φ Γ hφ hΓ)

end

end MLEJets.Bridge
