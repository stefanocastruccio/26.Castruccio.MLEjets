import MLEJets.Bridge.CorMaternRawPilot_52r
import MLEJets.GridTaper.Companion5bFallback
/-! # `thm:grid`(c), one step from the spectral moment pilot, smoothness unknown: the literal pilot, no measurability hypothesis
The pilot is the companion estimator started at the gridded ratio pilot, WITHOUT the replacement by a fixed value outside `(lo, hi)`. The clause is
that of `grid_paper_F_unknown_companion5bRaw_U_52r`; nothing is assumed on `β' ↦ bβ β'` outside `(lo, hi)`. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RvS
open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open Microergodic MLEJets MLEJets.Bridge MLEJets.Bridge.RawPilotR52r
variable {q r d J : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `O_P(1)` (outer probability) passes to a sequence that agrees with probability tending to one. -/
theorem P3OP_congr_whp {Ω F : Type*} [MeasurableSpace Ω] [Norm F] {P : Measure Ω} {X Y : ℕ → Ω → F} (hX : P3OP P X)
    (h : Tendsto (fun n => P {ω | Y n ω ≠ X n ω}) atTop (𝓝 0)) : P3OP P Y := by
  intro ε hε
  obtain ⟨K, hK⟩ := hX (ε / 2) (by linarith)
  have h2 := h.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨K, (hK.and h2).mono fun n ⟨h3, h4⟩ => ?_⟩
  calc P {ω | K < ‖Y n ω‖} ≤ P ({ω | K < ‖X n ω‖} ∪ {ω | Y n ω ≠ X n ω}) := measure_mono fun ω hω => by
        by_cases e : Y n ω = X n ω
        · left; change K < ‖X n ω‖; rw [← e]; exact hω
        · right; exact e
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h3 h4
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

/-- The gridded ratio pilot lies in `(lo, hi)` with probability tending to one. -/
theorem ratioPilot_mem_whp {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ} (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N))) (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P) :
    Tendsto (fun N => P {ω | C5b.ratioPilot D η N (ξ N ω).ofLp ∉ Set.Ioo lo hi}) atTop (𝓝 0) := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  have hβ := hD.mem
  obtain ⟨-, -, -, h4⟩ := C5b.thm5bFallback (D.shift N₀) bβ eβ ℓ f μ β γ γR lo hi β hβ hreg Ms' hD
  have h5 := h4 η hη1 hη2 (fun _ => Ω) (fun _ => inferInstance) (fun _ => P) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀))
  have hr := C5b.pilotRateH_le_one (D.shift N₀) Ms'.design.h_pos Ms'.design.h_tendsto
  set δ := min (β - lo) (hi - β)
  have hδ : 0 < δ := lt_min (by linarith [hβ.1]) (by linarith [hβ.2])
  refine (tendsto_add_atTop_iff_nat N₀).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h5 (δ / 2) (by linarith)) (Eventually.of_forall fun _ => zero_le)
    (hr.mono fun N hN => measure_mono fun ω hω => ?_)
  by_contra hc
  have hc' : ‖C5b.ratioPilot D η (N + N₀) (ξ (N + N₀) ω).ofLp - β‖ ≤ δ / 2 * ‖C5b.pilotRateH (D.shift N₀) N‖ := not_lt.1 hc
  have hle : |C5b.ratioPilot D η (N + N₀) (ξ (N + N₀) ω).ofLp - β| < δ := by
    rw [← Real.norm_eq_abs]
    calc _ ≤ δ / 2 * ‖C5b.pilotRateH (D.shift N₀) N‖ := hc'
      _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hN (by linarith)
      _ < δ := by linarith
  rw [abs_lt] at hle
  exact hω ⟨by linarith [min_le_left (β - lo) (hi - β)], by linarith [min_le_right (β - lo) (hi - β)]⟩

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The paper's pilot, literally**: the raw companion output started at the gridded ratio pilot, no replacement outside `(lo, hi)`, mapped by the
link `g` and put in the local scale. -/
def centPilotLit (x₀ : Jet p) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (b : Fin (J + 1) → Freq d → ℝ)
    (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (η : ℝ) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)) (n : ℕ)
    (ω : ∀ n, Fin (N n) → ℝ) : P3Vec (p + 2) :=
  scaledV Δ (ofJet x₀) n (g n (C5b.gnStep (gridDes h N m Lc K₀ cc χ b) bβ n (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n)) (ω n)))

/-- The ratio pilot lies in `(lo, hi)` with probability tending to one under the law of the data of the paper's model. -/
theorem cent_ratioPilot_mem (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    (b : Fin (J + 1) → Freq d → ℝ) :
    Tendsto (fun n => ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0
        {ω | C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n) ∉ Set.Ioo lo hi}) atTop (𝓝 0) := by
  set C := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have hξ : ∀ n, HasLaw (fun ω : C.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ (bβ β)).n n))))
      (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ (bβ β)).S (centFC L η0 x₀) n))
      ((C.toModel A).QM (C.toModel A).η0) := fun n => by
    have hS : M.toFoldCov.Sig n 0 η0 = (gridDes M.h M.N M.m Lc K₀ cc χ (bβ β)).S (centFC L η0 x₀) n :=
      P3FoldModelN.sig_eq_gridDes' (centSlice_fθ_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Ms n η0
    have h1 : C.Sig n 0 C.η0 = M.toFoldCov.Sig n 0 η0 :=
      (centNuisCovU_Sig_eq hH hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0
        (centSlice_pt_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η0)).trans
        (centNuisCov_Sig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0)
    exact P3CovData.hasLaw_stage_of_sig C A n (h1.trans hS)
  exact ratioPilot_mem_whp hreg Mc hD hη1 hη2 ((C.toModel A).QM (C.toModel A).η0) _ hξ

set_option maxHeartbeats 3200000 in
/-- **`thm:grid`(c), one step from the paper's spectral moment pilot, literally** (smoothness unknown; no fallback value; no hypothesis on the basis outside
`(lo, hi)`): the pilot of the smoothness lies in `(lo, hi)` and the pilot equals its version with any fallback value, both with probability tending to one; it is
`O_P(1)`; the one-step estimator from it is efficient under every `η ∈ H`. -/
theorem grid_c_literal_pilot (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5bR_52r (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β)
      (fun n => recC_52r (fun n => Real.log (C5b.Nh (gridDes h N m Lc K₀ cc χ (bβ β)) n)) β n) g)
    (b : Fin (J + 1) → Freq d → ℝ) :
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let ut := centPilotLit x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ b bβ η g
    let calU := centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
    Tendsto (fun n => P.QM P.η0 {ω | C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n) ∉ Ioo lo hi}) atTop (𝓝 0) ∧
    (∀ b₀ : ℝ, Tendsto (fun n => P.QM P.η0 {ω | ut n ω ≠
      centPilotRaw5bFB_52r x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ b bβ η lo hi b₀ g n ω}) atTop (𝓝 0)) ∧
    D.IsStageStat ut ∧ P3OP (P.QM P.η0) ut ∧
    ∀ es ∈ H,
    (∀ (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (T : ℕ → P.Ω → P3Vec (p + 2)),
      D.IsStageStat Ihat → P.AdmissibleI es ut Ihat → P.IsOneStep es calU ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (T : ℕ → P.Ω → P3Vec (p + 2)), P.IsOneStep es calU ut (fun n ω => P.Info n (ut n ω) es) T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  intro D P ut calU
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hmem : Tendsto (fun n => P.QM P.η0 {ω | C5b.ratioPilot (gridDes h N m Lc K₀ cc χ b) η n (ω n) ∉ Ioo lo hi}) atTop (𝓝 0) :=
    cent_ratioPilot_mem hH hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔ hh hh1 hm hreg Mc hD hη1 hη2 A b
  have hne : ∀ b₀ : ℝ, Tendsto (fun n => P.QM P.η0 {ω | ut n ω ≠
      centPilotRaw5bFB_52r x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ b bβ η lo hi b₀ g n ω}) atTop (𝓝 0) := fun b₀ =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmem (fun _ => zero_le) fun n => measure_mono fun ω hω hc =>
      hω (by simp only [ut, centPilotLit, centPilotRaw5bFB_52r, pilotRaw5bFB_52r, C5b.clampB_of_mem hc])
  have hpilot : P3OP (P.QM P.η0) ut := P3OP_congr_whp (centPilotRaw5bFB_OP_evU_52r hH hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h)
    noise h m hΔ hh hh1 hm hD.mem hreg Mc hD hη1 hη2 hg A b) (hne β)
  have hstat : D.IsStageStat ut := fun n ω ω' hω => by simp only [ut, centPilotLit, hω]
  refine ⟨hmem, hne, hstat, hpilot, fun es hes => ⟨fun Ihat T hIs hadm hT => ?_, fun T hT => ?_⟩⟩
  · exact grid_paper_F_unknown_onestep_U_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid hηs hG hG2 hΓ A es hes ut Ihat T hpilot hstat hIs hadm hT
  · exact grid_paper_F_unknown_onestep_U_exact_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid hηs hG hG2 hΓ A es hes ut T hpilot hstat hT
end RvS
