import MLEJets.Bridge.GridCompanion5bMaternEv
import MLEJets.GridTaper.Companion5bFallback
import MLEJets.Bridge.GridThmGridBundle47

/-!
# Main-text `thm:grid`(c)(b), general family, with the fallback 5(b) pilot: no HB

`grid_paper_F_unknown_companion5b_ev_HB` takes the measurability hypothesis HB (measurability of `β' ↦ B^h_j(k;β')`
on all of `ℝ`, where Assumption 4 says nothing outside `𝓑`). Here the companion one-step estimator is started at
the fallback pilot (the gridded ratio pilot if it lies in `𝓑`, a fixed `b₀ ∈ 𝓑` otherwise), and companion
Theorem 5(b) for it (`C5b.thm5bFallback`) needs no HB.

* `pilot5bFB`, **`pilot5bFB_OP`**, **`pilot5bFB_OP_ev`**: the scaled fallback one-step pilot is `O_P(1)`
  (from `thm5bFallback`; no `Thm5b'` and no HB hypothesis).
* `centPilot5bFB`, `centPilot5bFB_stage`, **`centPilot5bFB_OP_ev`**: on the centred model.
* **`grid_paper_F_unknown_companion5b_ev_FB`**: the (c)(b) clause of `grid_paper_F_unknown` with this pilot, for the
  general family; hypotheses: those of `grid_paper_F_unknown_companion5b_ev` without `h5` (and without HB), plus the
  fallback value `b₀ ∈ (lo, hi)`.
* **`thm_grid_general_bundle_FB`**: `thm_grid_general_bundle` with piece 4 replaced by the no-HB fallback clause.

All class 1 (no `sorry`, no `axiom`).
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d J : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The fallback 5(b) pilot: the re-centred one-step output from the ratio pilot `β̃` if `β̃ ∈ (lo, hi)`, from `b₀`
otherwise, mapped by the link and put in the local scale. -/
def pilot5bFB (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (β η lo hi b₀ : ℝ) (Δ : ℕ → Fin q → ℝ)
    (ϑ0 : P3Vec q) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q) (n : ℕ) (y : Fin (D.n n) → ℝ) : P3Vec q :=
  scaledV Δ ϑ0 n (g n (C5b.thetaHatC D bβ n β (C5b.clampB lo hi b₀ (C5b.ratioPilot D η n y)) y))

/-- **The fallback 5(b) pilot is `O_P(1)`** (abstract form; companion Theorem 5(b) for the fallback estimator,
`thm5bFallback`, needs no HB). -/
theorem pilot5bFB_OP {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaper (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P)
    {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg : LinkOK5b Δ ϑ0 (fun n => GaussianLean.gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β) g) :
    P3OP P (fun n ω => pilot5bFB D bβ β η lo hi b₀ Δ ϑ0 g n (ξ n ω).ofLp) := by
  obtain ⟨-, -, h3, h4⟩ := C5b.thm5bFallback D bβ eβ ℓ f μ β γ γR lo hi b₀ hb₀ hreg Mc hD
  have hpil := h4 η hη1 hη2 (fun _ => Ω) (fun _ => inferInstance) (fun _ => P) ξ hξ
  set Sg := (μ 0 ^ 2 * kappaChi D.χ D.L) • (C5b.gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹
  have hclt := h3 (fun _ => Ω) (fun _ => inferInstance) (fun _ => P) ξ hξ (fun N => C5b.ratioPilot D η N)
    (fun N => measurable_ratioPilot D η N) hpil (EuclideanSpace ℝ (Fin (J + 2))) inferInstance
    (multivariateGaussian 0 Sg) id HasLaw.id
  have hO := AsymptoticStats.TendstoInDistribution.isBigOP_one hclt
  intro ε hε
  obtain ⟨M, hM⟩ := hO (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨K', hK'⟩ := hg M
  refine ⟨K', (hM.and hK').mono fun n ⟨hn, hL⟩ => ?_⟩
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  simp only [Pi.one_apply, norm_one, mul_one] at hc
  refine absurd (hL _ fun j => ?_) (not_le.2 hω)
  refine le_trans ?_ hc
  refine le_trans (le_of_eq ?_) (abs_coord_le_norm _ j)
  congr 1
  simp only [C5b.thetaHatC, GaussianLean.sqrtD]
  rw [← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec_diagonal]

/-- **`pilot5bFB_OP` with the taper meeting the grid only eventually** (tail designs `D.shift N₀`). -/
theorem pilot5bFB_OP_ev {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P)
    {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg : LinkOK5b Δ ϑ0 (fun n => GaussianLean.gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β) g) :
    P3OP P (fun n ω => pilot5bFB D bβ β η lo hi b₀ Δ ϑ0 g n (ξ n ω).ofLp) := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  exact P3OP_of_shift N₀ (pilot5bFB_OP (D := D.shift N₀) hb₀ hreg Ms' hD hη1 hη2 P (fun N => ξ (N + N₀))
    (fun N => hξ (N + N₀)) (hg.shift N₀))

section cent

open GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The fallback 5(b) pilot on the centred model.** -/
def centPilot5bFB (x₀ : Jet p) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ)
    (β η lo hi b₀ : ℝ) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)) (n : ℕ) (ω : ∀ n, Fin (N n) → ℝ) :
    P3Vec (p + 2) :=
  pilot5bFB (gridDes h N m Lc K₀ cc χ (bβ β)) bβ β η lo hi b₀ Δ (ofJet x₀) g n (ω n)

lemma centPilot5bFB_stage {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {β η lo hi b₀ : ℝ} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)} :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.IsStageStat
      (centPilot5bFB x₀ N Δ h m Lc K₀ cc χ bβ β η lo hi b₀ g) :=
  fun n ω ω' hω => by simp only [centPilot5bFB, hω]

/-- **The fallback 5(b) pilot is `O_P(1)` under `P_{ϑ₀,η₀}` of the centred model** (`GridModelPaperEv`; no
`Thm5b'` and no HB hypothesis). -/
theorem centPilot5bFB_OP_ev {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b Δ (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    P3OP (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)
      (centPilot5bFB x₀ N Δ h m Lc K₀ cc χ bβ β η lo hi b₀ g) := by
  set C := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have hξ := centNuisCov_hasLaw_companion' hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (Lc := Lc) (K₀ := K₀)
    (cc := cc) (χ := χ) (b := bβ β) Ms A
  exact pilot5bFB_OP_ev hb₀ hreg Mc hD hη1 hη2 ((C.toModel A).QM (C.toModel A).η0) _ hξ hg

end cent

section unknown5bFB

open Set GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`(c)(b), general family, fallback 5(b) pilot, no HB**: the (b) clause of
`grid_paper_F_unknown` with the pilot the companion one-step estimator started at the gridded ratio pilot when it
lies in `𝓑 = (lo, hi)` and at a fixed `b₀ ∈ 𝓑` otherwise. Hypotheses: those of `grid_paper_F_unknown_companion5b_ev`
without companion Theorem 5(b') (now proved, `thm5bFallback`) and without HB. -/
theorem grid_paper_F_unknown_companion5b_ev_FB (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    -- the fallback value of the pilot
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
        A).2.2 (centPilot5bFB x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η lo hi b₀ g) Ihat T
        (centPilot5bFB_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A)
        (centPilot5bFB_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)) :=
  fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
        A).2.2 (centPilot5bFB x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η lo hi b₀ g) Ihat T
        (centPilot5bFB_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A)
        (centPilot5bFB_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)

end unknown5bFB

/-- **Main-text `thm:grid`, general family, bundled, no HB**: `thm_grid_general_bundle` with the (c)(b)
companion-pilot clause given by the fallback pilot (`grid_paper_F_unknown_companion5b_ev_FB`) instead of HB. -/
theorem thm_grid_general_bundle_FB :
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_compPilot_ev) ∧
    (type_of% @grid_paper_F_unknown) ∧
    (type_of% @grid_paper_F_unknown_companion5b_ev_FB) ∧
    (type_of% @centNuis_globalmle_transfer) ∧ (type_of% @centNuis_globalmle_transfer_norm0) ∧
    (type_of% @MaternGrid.MaternParams.matern_known_ML_anyBox) :=
  ⟨@P3FoldModelABH.grid_paper_F_known_ML, @P3FoldModelABH.grid_paper_F_known_compPilot_ev, @grid_paper_F_unknown,
    @grid_paper_F_unknown_companion5b_ev_FB, @centNuis_globalmle_transfer, @centNuis_globalmle_transfer_norm0,
    @MaternGrid.MaternParams.matern_known_ML_anyBox⟩

end MLEJets.Bridge
