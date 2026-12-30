import MLEJets.Bridge.P2CNuisRebase_51p

/-!
# `thm:part2`(c): local asymptotic normality at EVERY nuisance value (`thm:lk-main` (c4)) and the whole field `c`

Paper: `sections/part2.tex` l.33–38 (thm:part2(b): "no estimator … does better than the bound of Theorem
thm:efficiency, whatever the value of the nuisance"; (c): "(a)(iii) and (b) hold with the smoothness estimated");
`supp/part2.tex` l.69–72 ("(c1)–(c4) give `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0`, contiguity, and local asymptotic
normality at every `η ∈ H`"), l.570–571 (prop:nlbeta(b)), l.601–602 ("at `(ϑ₀,η)`, `η ∈ H`, … (V1)–(V3) hold with the
same constants"); l.556–557 (`d ≤ 3`: the range is a nuisance).

* **`affModelK_c_eta_51p`**: for the model of `thm:part2`(c) on prop:nlorders designs, `d ≤ 3`, at EVERY nuisance
  value `η`: the five conjuncts of `P2LkMain.c` — `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` under `P₀`, mutual
  contiguity, LAN at `(ϑ₀,η)` (`M.LAN η`, with the norming of the truth), `Zₙ(η) − Zₙ(η₀) → 0` under `P_{ϑ₀,η}`.
  Route: `p2GaussianCAtEigen_of_repMat` with `P2PaperHypNuisL2` at `η`: the `c`-part from `RepMatConcl` of the
  representation at `η₀` (`L2Rep.repMatConcl_L4c`, `NlBetaFamily.noisy_hypCL4`), the field `lanη` from the
  representation of the REBASED family `linkNlBeta … η` with the norming of the truth (`affRepK_localM_rb51p`,
  `affL2RepK_regL4`, `L2Rep.repMatConcl_L4` with `H = ∅`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.L2Noisy
open scoped Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **`thm:part2`(c), `thm:lk-main`(c1)–(c4) at EVERY nuisance value, `d ≤ 3`**: the five conjuncts of `P2LkMain.c`
for the model of `thm:part2`(c) on prop:nlorders designs, every envelope constant `s ≥ 0`, every `η`. -/
theorem affModelK_c_eta_51p (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (η : P2Vec r) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    M.LAN η ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro M
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set P' := linkNlBeta a Wq.data ha hdm hmβ τ0 η
  set Δ := P.natΔ L K xd σ0sq
  have hΔ : ∀ n b, 0 < Δ n b := P.natΔ_pos L K xd σ0sq
  set εb := (2 * β0 - (d : ℝ)) / 16
  have hεb0 : 0 ≤ εb := by
    have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
    simp only [εb]; linarith
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set Bs := P.noisyBase L K xd Δ hΔ σ0sq hσ
  set R := P.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
    (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z))
  set Bs' := P'.noisyBase L K xd Δ hΔ σ0sq hσ
  set R' := P'.noisyRepM L K xd Δ hΔ σ0sq hσ (affDrE a η L Δ σ0sq) (affD2rE a η L Δ σ0sq)
    (fun n b z => Real.exp s * (Δ n b * affEnv a η L σ0sq (affKap Δ L εb) n b z))
  have hc : P2IsCovModel M (fun n u => C.Sig n u C.η0) (fun n a => C.dSig n C.η0 a) C.Sig
      (fun n η a => C.Δ n a • C.dSig n η a) := C.isCovModel _
  -- part (c) at `η₀`: `RepMatConcl` with `H = {η}`
  have hLoc : R.LocalM :=
    affRepK_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK hfill
  have hR : R.RegL4 := affL2RepK_regL4 a ha hdm hmβ Wq τ0 η0 s L K xd Δ hΔ σ0sq hσ hD hxD
    (affKap Δ L εb) (fun n => affKap_nonneg Δ L hεb0 n) (fun n => affKap_le Δ L _ n)
  have hDr0 := aff_Dr0 a ha hdm hmβ Wq τ0 η0 L K xd Δ hΔ σ0sq hσ
  obtain ⟨C₀, hH⟩ := P.noisy_hypCL4 L K xd Δ hΔ σ0sq hσ _ _ _ hd hD hxD hDr0 (hLoc.2.2 0)
    (affK_cdirSum_tendsto a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill)
    (linkNlBeta_nuisDecayScore a Wq.data ha hdm hmβ τ0 η0 hd3 η)
  have hRM := R.repMatConcl_L4c (H := {η}) (fun e => P2CovData.dSymbη Bs e) (fun _ => P.cdirSum L Δ) hLoc hR
    (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact hH)
  have hW := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (affDrE a η0 L Δ σ0sq) (affD2rE a η0 L Δ σ0sq)
    (fun n b z => Real.exp s * (Δ n b * affEnv a η0 L σ0sq (affKap Δ L εb) n b z))
  have hrepD : ∀ᶠ n in atTop, ∀ b, (Bs.W n)⁻¹ * (M.Δ n b • C.dSig n C.η0 b) * ((Bs.W n)⁻¹)ᵀ = R.D n b :=
    Eventually.of_forall fun n b => by
      have e : R.D n b = l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq)
          (P2CovData.dSymb Bs n b) := by
        simp only [L2Rep.D]
        congr 1
        funext z
        exact hDr0 n b z
      rw [e, ← P2CovData.l2Rep_repD_int Bs n b (P.noisyDF_meas_int L Δ n P.η0 b).1
        (P.noisyDF_meas_int L Δ n P.η0 b).2]
      rfl
  -- part (a) in the coordinates of `η`: the rebased representation
  have hL' : R'.LocalM :=
    affRepK_localM_rb51p a ha hdm hmβ Wq τ0 η0 η s hs hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK hfill
  have hR' : R'.RegL4 := affL2RepK_regL4 a ha hdm hmβ Wq τ0 η s L K xd Δ hΔ σ0sq hσ hD hxD
    (affKap Δ L εb) (fun n => affKap_nonneg Δ L hεb0 n) (fun n => affKap_le Δ L _ n)
  have hRM' := R'.repMatConcl_L4 (w := fun _ => 0) (C₀ := 0) (d := 0) (H := (∅ : Set (P2Vec r))) hL' hR'
    (fun e h => absurd h (Set.notMem_empty e))
  have hW' := P'.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (affDrE a η L Δ σ0sq) (affD2rE a η L Δ σ0sq)
    (fun n b z => Real.exp s * (Δ n b * affEnv a η L σ0sq (affKap Δ L εb) n b z))
  have hDr0' := aff_Dr0 a ha hdm hmβ Wq τ0 η L K xd Δ hΔ σ0sq hσ
  have hNuis : P2PaperHypNuisL2 M C.Sig (fun n η a => C.Δ n a • C.dSig n η a) R.Eeta
      (fun n b e => l2Mat (R.ν n) (R.φ n) (P2CovData.dSymbη Bs e n b)) {η} id Bs.W η := by
    refine ⟨Set.mem_singleton η, fun n => ?_, Eventually.of_forall fun n b => ?_, fun n => C.Sig_pd n 0 η,
      ⟨R'.E, R'.D, Bs'.W, R'.Eeta, R'.Beta, fun n => ⟨Bs'.unit n, Bs'.eq n⟩, fun n u => (hW' n).2.2 u η,
        Eventually.of_forall fun n b => ?_, hRM'⟩⟩
    · have h := (hW n).2.2 0 η
      simp only [WithLp.toLp_zero] at h
      exact h
    · exact P2CovData.l2Rep_repD_int_eta Bs η n b (P.noisyDF_meas_int L Δ n η b).1
        (P.noisyDF_meas_int L Δ n η b).2
    · have e : R'.D n b = l2Mat (noisyMeasN volume (K n)) (noisyBasisN Bs'.f0 (xd n) (Bs'.W n)⁻¹ σ0sq)
          (P2CovData.dSymb Bs' n b) := by
        simp only [L2Rep.D]
        congr 1
        funext z
        exact hDr0' n b z
      rw [e]
      exact P2CovData.l2Rep_repD_int Bs' n b (P'.noisyDF_meas_int L Δ n P'.η0 b).1
        (P'.noisyDF_meas_int L Δ n P'.η0 b).2
  have hG := p2GaussianCAtEigen_of_repMat (M := M) (Sig := fun n u => C.Sig n u C.η0)
    (dSig := fun n a => C.dSig n C.η0 a) (SigN := C.Sig) (dSigN := fun n η a => C.Δ n a • C.dSig n η a)
    (Eη := R.Eeta) (B := fun n b e => l2Mat (R.ν n) (R.φ n) (P2CovData.dSymbη Bs e n b)) (H := {η}) (ι := id)
    hc.toP2IsCovAt hRM (V := Bs.W) (fun n => ⟨Bs.unit n, Bs.eq n⟩) hrepD hNuis (hc.identAt η)
  have hstab := p2_stab_of_repMat (M := M) (Sig := fun n u => C.Sig n u C.η0)
    (dSig := fun n a => C.dSig n C.η0 a) (SigN := C.Sig) (dSigN := fun n η a => C.Δ n a • C.dSig n η a)
    (Eη := R.Eeta) (B := fun n b e => l2Mat (R.ν n) (R.φ n) (P2CovData.dSymbη Bs e n b)) (H := {η})
    hc hRM (V := Bs.W) (fun n => ⟨Bs.unit n, Bs.eq n⟩) (fun n u => (hW n).2.2 u C.η0) hrepD
    (Set.mem_singleton η) hNuis.repη hNuis.repB
  exact ⟨hstab.1, hstab.2.1, hstab.2.2.1, hG.gauss.lan hG.h1 hG.h2 hG.hC hG.hnormD, hstab.2.2.2⟩

end MLEJets.NlBetaW
