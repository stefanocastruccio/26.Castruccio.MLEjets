import MLEJets.Bridge.NlBetaB_55a
import MLEJets.Bridge.NlBetaFarRate_55a
import MLEJets.Bridge.ThmPart2BLin_55a
import MLEJets.Bridge.NlBetaPertWitness_53v
import MLEJets.Bridge.NoisyHypsWitness_52v
import MLEJets.Bridge.ThmPart2CJointH_53a
import MLEJets.Bridge.Part2SharpRep_51m

/-!
# main-text `thm:part2`, all clauses, from the paper's assumptions

Paper: `sections/part2.tex` l.20–41 (`thm:part2`); `supp/part2.tex` `prop:nlbeta` (l.566–629).

* **`thm_part2_c_paper_55a`**: clause (c) for a GENERAL family (`NlBetaFamily`) on designs without large gaps
  (`prop:nlorders`: `QuasiUnifK2`, repeats allowed), as one theorem. Hypotheses: `ass:nlbeta` (`NlBetaAssH2_53o`,
  which contains `ass:scorebounds` on `Θ' × H'`, and `QuNearF3w`, `ass:F`(iii) at every point; supp l.541–549), `S`
  compact in `(0,∞)` with `σ₀²` in its interior (l.539), `Kₙ → ∞`, `Lₙ = log N_n` (l.538), bounded locations. No
  named analytic input. Conclusions: (a)(iii); (b) (LAN and stability, minimax bound at every `η ∈ H`, one-step at any
  `η*`); maximum likelihood over `Θ × H₁ × S` for every nonempty `H₁ ⊆ H` (`H₁ = H`, `{η*}`, `{η₀}`): existence,
  efficiency at the truth, and for a statistic of the data at every `η ∈ H`; the far-region rate of
  `prop:nlbeta`(c). Estimators are stated in the paper's coordinate (noise variance linear), and are functions of the
  data: the maximisation set and the one-step recipe do not use the truth beyond the local rescaling.
* **`thm_part2_c_LR_55a`**: (a)(iii) and (b) with the smoothness estimated on `ass:nlregular` designs (distinct
  locations, `2β₀ < 2m+2`).
* **`famWP_part2_c_55a`**: non-vacuity: every hypothesis of `thm_part2_c_paper_55a` holds for 53v's Matérn family with
  a genuine nuisance (`famWP`, `d ≥ 4`, cube grid), so all its conclusions hold with no input.
* **`thm_part2_paper_55a`**: the bundle of (a), (b), (c). Clause → declaration map in its docstring.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- **Main-text `thm:part2`(c), general family, designs without large gaps** (see the module docstring). -/
theorem thm_part2_c_paper_55a (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    -- (a)(iii): the information about every jet term is as large as the model allows (`ass:infoeps`)
    (P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) ∧
      P.NlBetaA_55a L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ γ (P2Atoms.triv (q + 1) r K)) ∧
    -- (b): LAN, stability in the nuisance, eigenvalues of `Γₙ`
    ((∃ cE : ℝ, 0 < cE ∧ ∀ᶠ n in atTop, P2EigIn (M.Γn n P.η0) cE ((q + 1 : ℕ) : ℝ)) ∧
      ∀ η ∈ H, M.LAN η ∧ Tendsto (fun n => M.Γn n η - M.Γn n P.η0) atTop (𝓝 0) ∧
        TendstoInMeasure (M.QM P.η0) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 ∧
        P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 P.η0) ∧
        TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0) ∧
    -- (b): no estimator does better than the bound, whatever the value of the nuisance
    (∀ η ∈ H, LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper η) ∧
    -- (b): the one-step estimator, nuisance fixed at any `η* ∈ H`, attains it, whatever the value of the nuisance
    (∀ ηs ∈ H, ∀ vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1),
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt → P2OP (M.QM P.η0) vt → ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ
        (P.oneStep_55a L K xd σ0sq hσ ηs vt (fun n ω => P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω))) η) ∧
    -- maximum likelihood over `Θ × H₁ × S`, `H₁ ⊆ H` nonempty (`H₁ = H` joint, `H₁ = {η*}` nuisance fixed)
    (∀ H₁ ⊆ H, H₁.Nonempty →
      (IsCompact H₁ → ∃ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh ∧
        (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh ∧ (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat eh) ∧
      ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh →
        P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) P.η0 ∧
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh → ∀ η ∈ H,
          P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) η)) ∧
    -- the far region: `Lₙ ≤ −cN_n^d(log Kₙ)^{-C}` on `{|β−β₀| ≥ C₀/Lₙ}` for every `C₀ ≥ 2`, w.p. → 1
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => M.QM P.η0
      {ω | ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ p ∈ P2far M (Fin.castSucc P.iβ) L C₀
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H n,
        -(c₁ * noiseFreq P.β0 (K n) ^ d * Real.log (K n) ^ (-C₁)) ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0)) := by
  intro M
  have h52 := h.base
  have hxD := hQ.1
  have hIE := P.nlbeta_infoEps_paper_55a L K xd σ0sq h52 hF3 hσ hd hLn hD hQ (P2Atoms.triv (q + 1) r K) hK
  refine ⟨⟨hIE, P.nlbeta_a_paper_55a L K xd _ _ σ0sq hσ h52 hF3 hd hLn hD hQ _ hK⟩, P.nlbeta_lan_stab_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD,
    fun η hη => P.nlbeta_lamMin_eta_55a L K xd σ0sq hσ h52 hLn hK hIE hd hD hxD hη,
    fun ηs hηs vt hvs hvt => P.nlbeta_onestep_exact_55a L K xd σ0sq hσ h52 hLn hK hIE hd hD hxD ηs hηs vt hvs hvt,
    fun H₁ hH₁ hne => ⟨fun hc => P.nlbeta_exists_isMax_55a L K xd σ0sq hσ h hSc hSp hS _ hH₁ hc hne,
      fun uh eh hmax => ?_⟩,
    nlbeta_far_rate_55a h hd L K xd σ0sq hσ hSc hSp hS hLn hK hQ _⟩
  have hE := P.nlbeta_c_sub_55a L K xd σ0sq hσ h hF3 hSc hSp hS hLn hK hd hD hQ (P2Atoms.triv (q + 1) r K) hH₁ hne
    uh eh hmax
  exact ⟨P.eff_of_expand_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD h52.η0mem hE,
    fun hs η hη => P.eff_all_of_expand_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD hs hE hη⟩

/-- **`thm:part2`(c), (a)(iii) and (b) with the smoothness estimated, on `ass:nlregular` designs** (`NlRegData`;
distinct locations). Maximum likelihood on these designs is not covered. -/
theorem thm_part2_c_LR_55a (h52 : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (hLR : MLEJets.Part1Lower.NlRegData (2 * P.β0) K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    -- (a)(iii): the information about every jet term is as large as the model allows (`ass:infoeps`)
    (P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) ∧
      P.NlBetaA_55a L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ γ (P2Atoms.triv (q + 1) r K)) ∧
    -- (b): LAN, stability in the nuisance, eigenvalues of `Γₙ`
    ((∃ cE : ℝ, 0 < cE ∧ ∀ᶠ n in atTop, P2EigIn (M.Γn n P.η0) cE ((q + 1 : ℕ) : ℝ)) ∧
      ∀ η ∈ H, M.LAN η ∧ Tendsto (fun n => M.Γn n η - M.Γn n P.η0) atTop (𝓝 0) ∧
        TendstoInMeasure (M.QM P.η0) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 ∧
        P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 P.η0) ∧
        TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0) ∧
    -- (b): no estimator does better than the bound, whatever the value of the nuisance
    (∀ η ∈ H, LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper η) ∧
    -- (b): the one-step estimator, nuisance fixed at any `η* ∈ H`, attains it, whatever the value of the nuisance
    (∀ ηs ∈ H, ∀ vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1),
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt → P2OP (M.QM P.η0) vt → ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ
        (P.oneStep_55a L K xd σ0sq hσ ηs vt (fun n ω => P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω))) η) := by
  intro M
  have hIE := P.nlbeta_infoEps_LR_55a L K xd σ0sq h52 hF3 hσ hd hLn hD hxD hx hLR (P2Atoms.triv (q + 1) r K) hK
  exact ⟨⟨hIE, P.nlbeta_a_LR_55a L K xd _ _ σ0sq hσ h52 hF3 hd hLn hD hxD hx hLR _ hK⟩, P.nlbeta_lan_stab_55a L K xd σ0sq hσ h52 hLn hK hIE _ hd hD hxD,
    fun η hη => P.nlbeta_lamMin_eta_55a L K xd σ0sq hσ h52 hLn hK hIE hd hD hxD hη,
    fun ηs hηs vt hvs hvt => P.nlbeta_onestep_exact_55a L K xd σ0sq hσ h52 hLn hK hIE hd hD hxD ηs hηs vt hvs hvt⟩

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge.R55a

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53m
  MLEJets.Part1Lower MLEJets.Bridge.R53v

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Non-vacuity of `thm_part2_c_paper_55a` with a genuine nuisance**: for the Matérn family perturbed by
`η₁(1+|ω|²)^{-d/2}` (`famWP`, `d ≥ 4`, `H = B̄(0,1)`, `S = [σ₀²/2, 2σ₀²]`, cube grid with `Kₙ = n`), every
hypothesis holds: the package, `QuNearF3w`, `S`, the design. The nuisance score does not vanish. -/
theorem famWP_part2_c_55a (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∃ c C CG : ℝ,
      (famWP hd).NlBetaAssH2_53o (thWb d) (thW d) (closedBall 0 1) (ball 0 (2 * 1))
        ((d : ℝ) - 1 / 8) ((d : ℝ) + 1) (fun _ => 2) (d : ℝ)
        (fun θ _ ω a => mD2ℓ θ ω a) (pertDη (gW (d : ℝ))) c C ∧
      (famWP hd).QuNearF3w (thW d) (fun _ => 2) CG) ∧
    IsCompact (Icc (σ0sq / 2) (2 * σ0sq)) ∧ Icc (σ0sq / 2) (2 * σ0sq) ⊆ Ioi 0 ∧
    Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq ∧ Bornology.IsBounded (unitCube d) ∧
    P1ScoreFamily.QuasiUnifK2 (unitCube d) (fun n => n) (cubePt d) ∧
    (∀ θ η (ω : EuclideanSpace ℝ (Fin d)), pertDη (q := 3) (gW (d : ℝ)) θ η ω ≠ 0) ∧
    -- hence, e.g., a joint maximiser exists that is efficient at every `η ∈ H` (one of the conclusions)
    (∃ uh eh, ((famWP hd).nlModel_55a (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq hσ
        (P2Atoms.triv (3 + 1) 1 (fun n => n))).IsMax
        ((famWP hd).nlModel_55a (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq hσ
          (P2Atoms.triv (3 + 1) 1 (fun n => n))).L
        ((famWP hd).noisyRawSet_52m (fun n => Lsc (famWP hd).β0 n)
          ((famWP hd).natΔ (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq (thWb d)
          (Icc (σ0sq / 2) (2 * σ0sq))) (closedBall 0 1) uh eh ∧
      ∀ η ∈ closedBall (0 : P2Vec 1) 1, (famWP hd).EffAt_55a (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq hσ
        (fun n ω => linU_53p ((famWP hd).natΔ (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq n
          (uh n ω)) η) := by
  obtain ⟨c, C, CG, h, hF3, -, -, -, -, -, -, -, hg3⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  have hSc : IsCompact (Icc (σ0sq / 2) (2 * σ0sq)) := isCompact_Icc
  have hSp : Icc (σ0sq / 2) (2 * σ0sq) ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le (by positivity) hs.1
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hQ : P1ScoreFamily.QuasiUnifK2 (unitCube d) (fun n => n) (cubePt d) := MLEJets.Bridge.NoisyScaleR52v.cube_quasiUnifK2_52v hd
  refine ⟨⟨c, C, CG, h, hF3⟩, hSc, hSp, hS, unitCube_bounded, hQ, hg3, ?_⟩
  have hML := ((famWP hd).thm_part2_c_paper_55a (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq hσ h hF3 hSc
    hSp hS (fun n => rfl) tendsto_id hd unitCube_bounded hQ).2.2.2.2.1 _ subset_rfl ⟨_, h.base.η0mem⟩
  obtain ⟨uh, eh, hmax, hs, -⟩ := hML.1 h.base.Hcpt
  exact ⟨uh, eh, hmax, (hML.2 uh eh hmax).2 hs⟩

/-- **Main-text `thm:part2`, all clauses, from the paper's assumptions**.

| clause | declaration |
|---|---|
| (a)(i) bounds, every design; (a)(ii) noise variance | `P1ScoreFamily.part2_a_every_design_paper_51m` |
| (a)(iii) designs without large gaps, smoothness known | `P1ScoreFamily.part2_a_iii_nlorders_51m` |
| (a)(iii) boundary order, sharp constant, wider class | `P1ScoreFamily.part2_a_iii_sharp_51m` |
| (b) minimax at every nuisance value (and one step, ML in the chart) | `P1ScoreFamily.part2_b_Sc_paper_52f` |
| (b) one step, nuisance at any `η*`, paper's coordinate | `P1ScoreFamily.part2_b_onestep_lin_55a` |
| (b) ML over `Θ × H₁ × S`, every `η ∈ H`, paper's coordinate | `P1ScoreFamily.part2_b_ml_lin_55a` |
| (c) all of (a)(iii), (b), ML, general family, designs without large gaps | `NlBetaFamily.thm_part2_c_paper_55a` |
| (c) (a)(iii), (b), general family, `ass:nlregular` designs | `NlBetaFamily.thm_part2_c_LR_55a` |
| (c) nuisance known, smaller package | `NlBetaFamily.nlbeta_c_paper_55a` |
| (c) "models that include Matérn in every dimension": `d ≥ 4`, genuine nuisance | `famWP_part2_c_55a` |
| (c) Matérn, `d ≤ 3`, range a nuisance maximised over `H` | `NlBetaW.thm_part2_c_jointH_eta_paper_53a` |

 `ass:nlregular` with repeated locations). -/
theorem thm_part2_paper_55a :
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_every_design_paper_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_nlorders_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_sharp_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_Sc_paper_52f) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_onestep_lin_55a) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_ml_lin_55a) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_paper_55a) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_LR_55a) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a) ∧
    (type_of% @MLEJets.Bridge.R55a.famWP_part2_c_55a) ∧
    (type_of% @MLEJets.NlBetaW.thm_part2_c_jointH_eta_paper_53a) := by
  exact ⟨@MLEJets.Bridge.P1ScoreFamily.part2_a_every_design_paper_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_nlorders_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_sharp_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_Sc_paper_52f,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_onestep_lin_55a,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_ml_lin_55a,
    @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_paper_55a,
    @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_LR_55a,
    @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a,
    @MLEJets.Bridge.R55a.famWP_part2_c_55a,
    @MLEJets.NlBetaW.thm_part2_c_jointH_eta_paper_53a⟩

end MLEJets.Bridge.R55a
