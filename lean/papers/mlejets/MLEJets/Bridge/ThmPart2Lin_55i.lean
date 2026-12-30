import MLEJets.Bridge.LinExper_55i
import MLEJets.Bridge.ThmPart2_55g
import MLEJets.Bridge.SemiparRowBundle_53p

/-!
# `thm:part2` and `thm:semipar`, minimax bound and attainment in the paper's coordinate; the noise information

Review `review_part2_55g`, B1 and B2.

* B2: **`P1ScoreFamily.noise_info_le_55i`**, `NlBetaFamily.noise_info_le_55i`: `I_{n,εε} ≤ n/(2σ_ε⁴)`, every `n`, every design.
* B1, (b): **`P1ScoreFamily.part2_b_lamMin_lin_55i`** (every `η ∈ H'`), `EffK_55i` (= `EffK_55a` with the local alternatives
  in the paper's coordinate), **`part2_b_ml_lin_55i`**, **`part2_b_onestep_lin_55i`**.
* B1, (c): **`NlBetaFamily.part2_c_lamMin_lin_55i`** (designs of `prop:nlorders`), **`part2_c_LR_lamMin_lin_55i`**
  (`ass:nlregular`, `NlRegData`), from the design-free `nlbeta_lamMin_lin_55i`.
* `thm:semipar`(b) has the same defect in branches (ii), (iii) (`semipar_noisy_{ii,iii}_klfwd_52l`) and (iv)
  (`semipar_iv_lamMin_same_{J_,}53p`, `_D_55c`). Linear versions: **`semipar_ii_lamMin_lin_55i`**, **`semipar_iii_lamMin_lin_55i`**,
  **`semipar_iv_lamMin_lin_55i`** (general jets, `ass:infoeps` derived from the design; covers `_same_53p` and `_same_D_55c`),
  `semipar_iv_lamMin_lin_J_55i` (`ass:infoeps` as an input, any design).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.Skeleton.LK ProbabilityTheory

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq
local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

include hσ in
/-- **`thm:part2`(a)(i), the noise variance: `I_{n,εε} ≤ n/(2σ_ε⁴)`** for every `n` and every set of locations. -/
theorem noise_info_le_55i (n : ℕ) : P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) ≤ (K n : ℝ) / (2 * σ0sq ^ 2) := by
  have hSf : (specCov volume (x n) fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)).PosSemidef :=
    specCov_posSemidef (μ := volume) (x n) (fun ω => (Real.exp_pos _).le) (P.integrable_exp _ _)
  have hup := trace_inv_sq_le (P.S0 K x σ0sq n) (posDef_add_noise hSf hσ).isHermitian σ0sq hσ
    (by unfold S0; rwa [add_sub_cancel_right])
  have hD : P.rawDS K x n (Fin.last q) = 1 := by
    ext i j; simp [P1ScoreFamily.rawDS, P1ScoreFamily.rawDF, specCov]
  simp only [P1ScoreFamily.rawInfo, Matrix.of_apply, hD, Matrix.mul_one]
  calc _ ≤ (K n : ℝ) / σ0sq ^ 2 / 2 := by linarith
    _ = _ := by field_simp

/-- **Efficiency under `P_{ϑ₀,η}`**, smoothness known, everything in the paper's coordinate: the expansion, the
attainment under the local alternatives `ϑ^ε = ϑ₀^ε + Δₙh` (noise variance linear), the limit law. -/
def EffK_55i (T : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → Fin (q + 1) → ℝ) (η : P2Vec r) : Prop :=
  AsymptoticStats.ConvP (Pb (Cw).covData.toExper η) (fun n ω =>
    ‖T n ω - ((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω‖) ∧
  AttainsAt (Cw).linExper_55i T η ∧
  ((∀ n, Measurable (T n)) →
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => (Cw).covData.toExper.Γ (φ k) η) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id
        (fun k => Pb (Cw).covData.toExper η (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))

lemma jetLower_55i {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {σ0sq : ℝ} (hd : 1 ≤ d)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (h : P.InfoEpsJet K x σ0sq) : P.JetInfoLower K x σ0sq := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact P.jetInfoLower_of_infoEpsJet hK hγd h

/-- `Δ_ε → 0` and `KₙΔ_ε² = O(1)` for the natural norming, from `ass:infoeps` (lower form). -/
lemma noiseRate_55i (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    Tendsto (fun n => (Cw).Δ n (Fin.last q)) atTop (𝓝 0) ∧
      ∃ B : ℝ, ∀ᶠ n in atTop, (Cw).Δ n (Fin.last q) ^ 2 * ((Cw).K n : ℝ) ≤ B := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  exact ⟨hΔ0 _, hnE⟩

/-- From the log-chart alternatives (`EffK_55a`) to the paper's (`EffK_55i`). -/
theorem EffK_55a.lin_55i (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r}
    {T : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → Fin (q + 1) → ℝ} (h : P.EffK_55a K x σ0sq hσ T η) :
    P.EffK_55i K x σ0sq hσ T η := by
  obtain ⟨h1, h2⟩ := P.noiseRate_55i K x σ0sq hσ hd hγd hK hjet hD hxD
  exact ⟨h.1, attainsAt_lin_55i _ (noiseChart_P1_55i P K x _ _ σ0sq hσ) h1 h2 h.2.1, h.2.2⟩

/-- The minimax bound in the paper's coordinate at every `η ∈ H'`, from the lower form of `ass:infoeps`. -/
theorem lamMin_lin_of_jetInfoLower_55i (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H') :
    LamMinimaxAt (Cw).linExper_55i η := by
  obtain ⟨h1, h2⟩ := P.noiseRate_55i K x σ0sq hσ hd hγd hK hjet hD hxD
  exact lamMinimaxAt_lin_55i _ (noiseChart_P1_55i P K x _ _ σ0sq hσ) h1 h2
    ((P.part2_b_infoeps_51m hσ hU hd hγd hD K x hxD hK hjet
      (fun e he => P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hjet he)).1 η hη)

/-- **`thm:part2`(b): no estimator does better than the bound of `thm:efficiency`, whatever the value of the nuisance**,
local parameter `Δₙ⁻¹(ϑ^ε − ϑ₀^ε)` with `σ_ε²` itself as the last coordinate. -/
theorem part2_b_lamMin_lin_55i (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) :
    ∀ η ∈ P.H', LamMinimaxAt (Cw).linExper_55i η := fun _ hη =>
  P.lamMin_lin_of_jetInfoLower_55i K x σ0sq hσ hU hd hγd hK (P.jetLower_55i hd hK hγd hjet) hD hxD hη

/-- **`thm:part2`(b), maximum likelihood over `Θ × H₁ × S`**: `part2_b_ml_lin_55a` with the alternatives linear too. -/
theorem part2_b_ml_lin_55i (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) (hJ : P.JointC2)
    {H H₁ : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    {η : P2Vec r} (hηH : η ∈ H) {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (Δw) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cw).covData.Sig n (noisyLinG (Δw) σ0sq n v) η))
        (multivariateGaussian 0 ((Cw).covData.Sig n 0 η))).toReal)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (Cw).covData.toExper.L (Pb (Cw).covData.toExper η) (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ S) :
    P.EffK_55i K x σ0sq hσ (fun n ω => noisyLinH (Δw) σ0sq n (S n ω).1) η :=
  EffK_55a.lin_55i P K x σ0sq hσ hd hγd hK (P.jetLower_55i hd hK hγd hjet) hD hxD
    (P.part2_b_ml_lin_55a K x σ0sq hσ hU hd hγd hK hD hxD hjet hJ hHc hHv hH hH₁ hne hηH hΘ hΘU hSc hSpos hS0 hkl hS)

/-- **`thm:part2`(b), the one-step estimator**: `part2_b_onestep_lin_eta_55g` with the alternatives linear too. -/
theorem part2_b_onestep_lin_55i (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) {η : P2Vec r} (hη : η ∈ P.H')
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : AsymptoticStats.BddP (Pb (Cw).covData.toExper η) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb (Cw).covData.toExper η)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Il n ω i j -
        (kLin_53p (Δw) σ0sq n (Tl n ω) i)⁻¹ * (Cw).covData.toExper.I n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs i j *
          (kLin_53p (Δw) σ0sq n (Tl n ω) j)⁻¹)) :
    P.EffK_55i K x σ0sq hσ (fun n ω => oneStepLin_53p (Δw) σ0sq n (Tl n ω) (Il n ω)
      ((Cw).covData.toExper.sc n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs ω)) η :=
  EffK_55a.lin_55i P K x σ0sq hσ hd hγd hK (P.jetLower_55i hd hK hγd hjet) hD hxD
    (P.part2_b_onestep_lin_eta_55g K x σ0sq hσ hU hd hγd hK hD hxD hjet hη hηs hD2c hT hadm)

/-! ### `thm:semipar`, branches (ii), (iii) -/

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

/-- **`thm:semipar`(b), branch (ii)** (`ass:infoeps` of the working model), minimax bound in the `h_⋆`-model at `f_⋆`, paper's
coordinate. No identifiability is needed for this clause. -/
theorem semipar_ii_lamMin_lin_55i (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) :
    LamMinimaxAt ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).linExper_55i (P.augN A hs).η0 :=
  (P.augN A hs).lamMin_lin_of_jetInfoLower_55i K x σ0sq hσ hU hd hγd hK
    (P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK (P.jetLower_55i hd hK hγd hjet))
    hD hxD (P.augN A hs).η0_mem

/-- **`thm:semipar`(b), branch (iii)** (`ass:nlnondeg`, designs without large gaps), paper's coordinate. -/
theorem semipar_iii_lamMin_lin_55i (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) :
    LamMinimaxAt ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).linExper_55i (P.augN A hs).η0 :=
  (P.augN A hs).lamMin_lin_of_jetInfoLower_55i K x σ0sq hσ hU hd hγd hK
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hD hQ.1 (P.augN A hs).η0_mem

end P1ScoreFamily

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

include hσ in
/-- **`I_{n,εε} ≤ n/(2σ_ε⁴)`**, every `n`, every design, smoothness unknown (centred or raw coordinates). -/
theorem noise_info_le_55i (n : ℕ) : P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) ≤ (K n : ℝ) / (2 * σ0sq ^ 2) := by
  have hSf : (specCov volume (xd n) fun ω => Real.exp (P.ℓ P.ϑ0 P.η0 ω)).PosSemidef :=
    specCov_posSemidef (μ := volume) (xd n) (fun ω => (Real.exp_pos _).le) (P.integrable_exp _ _)
  have hup := trace_inv_sq_le (P.rawS0 K xd σ0sq n) (posDef_add_noise hSf hσ).isHermitian σ0sq hσ
    (by unfold rawS0; rwa [add_sub_cancel_right])
  have hD : P.rawDS L K xd n (Fin.last q) = 1 := by
    ext i j; simp [rawDS, rawDF, specCov]
  simp only [rawInfo, Matrix.of_apply, hD, Matrix.mul_one]
  calc _ ≤ (K n : ℝ) / σ0sq ^ 2 / 2 := by linarith
    _ = _ := by field_simp

/-- **The minimax bound in the paper's coordinate, smoothness unknown**, at every `η ∈ H`, from `ass:infoeps`. -/
theorem nlbeta_lamMin_lin_55i (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r} (hη : η ∈ H) :
    LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i η := by
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD (P2Atoms.triv (q + 1) r K) hK
  exact lamMinimaxAt_lin_55i (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ)
    (noiseChart_nlBeta_55i P L K xd _ _ σ0sq hσ) hnz.2 ⟨_, hnz.1⟩
    (P.nlbeta_lamMin_eta_55a L K xd σ0sq hσ h hLn hK hIE hd hD hxD hη)

/-- **`thm:part2`(c), the minimax bound** ("no estimator […] does better", smoothness estimated), designs without large
gaps, every `η ∈ H`, local parameter `Δₙ⁻¹(ϑ^{c,ε} − ϑ₀^{c,ε})` with `σ_ε²` itself. -/
theorem part2_c_lamMin_lin_55i (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd) :
    ∀ η ∈ H, LamMinimaxAt
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i η := fun _ hη =>
  P.nlbeta_lamMin_lin_55i L K xd σ0sq hσ h hLn hK
    (P.nlbeta_infoEps_paper_55a L K xd σ0sq h hF3 hσ hd hLn hD hQ (P2Atoms.triv (q + 1) r K) hK) hd hD hQ.1 hη

/-- **`thm:part2`(c), the minimax bound, `ass:nlregular` designs** (`NlRegData`, distinct locations). For the wider
predicate use `nlbeta_lamMin_lin_55i` with the corresponding `ass:infoeps`. -/
theorem part2_c_LR_lamMin_lin_55i (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (hLR : MLEJets.Part1Lower.NlRegData (2 * P.β0) K xd) :
    ∀ η ∈ H, LamMinimaxAt
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i η := fun _ hη =>
  P.nlbeta_lamMin_lin_55i L K xd σ0sq hσ h hLn hK
    (P.nlbeta_infoEps_LR_55a L K xd σ0sq h hF3 hσ hd hLn hD hxD hx hLR (P2Atoms.triv (q + 1) r K) hK) hd hD hxD hη

/-! ### `thm:semipar`, branch (iv) -/

variable (hs : HStar d γ') (hγ : 0 ≤ γ')

/-- **`thm:semipar`(iv)(b), `ass:infoeps` of the working family as an input**, paper's coordinate, working scale `Δₙ`. -/
theorem semipar_iv_lamMin_lin_J_55i
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    LamMinimaxAt ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).η0 ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) := by
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD (P2Atoms.triv (q + 1) r K) hK
  obtain ⟨h1, h2⟩ := P.semipar_iv_lamMin_same_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK hIE A0 Aw hd hD hxD
  exact ⟨lamMinimaxAt_lin_55i ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ) (noiseChart_nlBeta_55i _ L K xd _ _ σ0sq hσ) hnz.2 ⟨_, hnz.1⟩ h1, h2⟩

/-- **`thm:semipar`(iv)(b)**, general jets, designs without large gaps, `ass:infoeps` derived, paper's coordinate. -/
theorem semipar_iv_lamMin_lin_55i
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd) :
    LamMinimaxAt ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).η0 ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) :=
  P.semipar_iv_lamMin_lin_J_55i L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (P.nlbeta_infoEps_paper_55a L K xd σ0sq h hF3 hσ hd hLn hD hQ Aw hK) A0 Aw hd hD hQ.1

end NlBetaFamily

end MLEJets.NlBeta
end
