import MLEJets.Bridge.GridCompanionPilotJ
import MLEJets.Bridge.GridPaperF
import MLEJets.GridTaper.Companion5bStatementC2
import MLEJets.Bridge.P3L2RepFoldN
import AsymptoticStats.Rates.Slutsky

/-!
# Companion Theorem 5(b) (`Thm5b'`) as the pilot of main-text `thm:grid`(c)(b) (P6)

Main-text `thm:grid`(c): "parts (a), (b) hold with the smoothness unknown"; for (b) the pilot is the unknown-smoothness
one-step estimator of [companion, Theorem 5(b)] started from the gridded ratio pilot.

`grid_paper_F_unknown` (b) takes the pilot as `P3OP` under `P_{ϑ₀,η₀}` of the centred model (`centNuisCov`) of a
local-scale pilot `Δₙ⁻¹(ϑ̃ᶜ - ϑ₀ᶜ)`, together with `IsStageStat`. This file discharges both from `Thm5b'`.

* `gridDes`: the companion design on the grid `hₙ mₙ`.
* **`P3FoldModelN.sig_eq_gridDes`**: the stage-`n` covariance at `u = 0` of a stage-dependent
  folded model whose truth density is `gE f` at every stage is the companion's grid covariance `D.S f n`.
* **`P3CovData.hasLaw_stage_of_sig`**: under `P_{ϑ₀,η₀}` the stage-`n` data have law `N(0,S)` once `Σₙ(0,η₀) = S`.
* `measurable_ratioPilot`: the ratio pilot is a measurable statistic.
* `scaledV`, `LinkOK5b`: the local-scale map and the link condition from the companion coordinates
  `(μ̂ᶜ₀, μ̂₁, …, μ̂_J, β̂)` (normed by `D^{e 1/2}`) to the centred jet.
* `linkOK5b_of_rates`: `LinkOK5b` from a pure link bound in rates `rₙⱼ` and `√(D^e_{n,jj}) rₙⱼ ≥ c > 0`.
* **`pilot5b_OP`** (abstract): `Thm5b'` (conclusions (3) and (4)) + `LinkOK5b` ⇒ the scaled one-step pilot from the
  ratio pilot is `O_P(1)`.
* `centFC`, `centSlice_fθ_zero`, **`centNuisCov_hasLaw_companion`**: the centred model's stage data have the
  companion law `N(0, D.S f n)`, `f = exp L_{η₀}(ϑ₀,·)`.
* **`grid_paper_F_unknown_companion5b`**: the (b) clause of `grid_paper_F_unknown` with this pilot, the pilot
  hypotheses discharged. Kept: `Thm5b'` (taken as hypothesis; being proved elsewhere), the companion's conditions
  (`RegC2`, `GridModelPaper` at the true `β`, `AssD`), the paper's tuning range for `η`, and the link `LinkOK5b`.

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

/-- The companion design on the grid `hₙ mₙ` (`N` points at stage `n`). -/
def gridDes (h : ℕ → ℝ) (N : ℕ → ℕ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (L K₀ c : ℝ) (χ : Freq d → ℝ)
    (b : Fin (J + 1) → Freq d → ℝ) : GridDesign d J where
  L := L
  K₀ := K₀
  c := c
  h := h
  n := N
  pts := m
  χ := χ
  b := b

namespace P3FoldModelN

variable (M : P3FoldModelN q r d)

variable {M}

/-- **The stage-`n` covariance at the truth is the companion's grid covariance**, when the truth density at every
stage is the even part `gE f` of a companion density `f`. -/
theorem sig_eq_gridDes {f : Freq d → ℝ} (hf : ∀ n, M.fθ n M.ϑ0 = CompanionLoc.gE f) {L K₀ c : ℝ}
    {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
    {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaper (gridDes M.h M.N M.m L K₀ c χ b) f μ e β γ γR) (n : ℕ) (η : P3Vec r) :
    M.toFoldCov.Sig n 0 η = (gridDes M.h M.N M.m L K₀ c χ b).S f n := by
  have hF : M.toFoldCov.F n 0 η = foldE (M.h n) (CompanionLoc.gE f) := by
    show foldE (M.h n) (M.fθ n (M.ptS n 0)) = _
    rw [M.ptS_zero, hf]
  show specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set E).indicator (M.toFoldCov.F n 0 η)) = _
  rw [hF]
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (M.hh n) CompanionLoc.dotB_apply (M.m n)
    (Mc.foldDens_gE (M.hh n) (M.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (Mc.density.integrable Mc.two_beta) (M.h n) (M.m n)).symm

end P3FoldModelN

/-- **Stage-`n` marginal from the covariance**: under `P_{ϑ₀,η₀}` (any atoms) the stage-`n` data have law
`N(0,S)` when `Σₙ(0,η₀) = S`. -/
theorem P3CovData.hasLaw_stage_of_sig (Dc : P3CovData q r) (A : P3Atoms q r Dc.N) (n : ℕ)
    {S : Matrix (Fin (Dc.N n)) (Fin (Dc.N n)) ℝ} (hS : Dc.Sig n 0 Dc.η0 = S) :
    HasLaw (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n))))
      (multivariateGaussian 0 S) ((Dc.toModel A).QM (Dc.toModel A).η0) := by
  have hmeas : Measurable (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  show (Measure.infinitePi fun n => Dc.law n 0 Dc.η0).map
    (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) = _
  have e : (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) =
      (WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ fun ω : Dc.Ω => ω n := rfl
  rw [e, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]
  unfold P3CovData.law
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  have e2 : ((WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ WithLp.ofLp) = id := by
    funext x; simp
  rw [e2, Measure.map_id, hS]

/-! ### The ratio pilot is a statistic -/

lemma continuous_coefVal {n : ℕ} (w : Fin n → ℂ) : Continuous (fun y : Fin n → ℝ => coefVal w y) := by
  unfold coefVal; fun_prop

/-- The gridded ratio pilot is measurable in the data. -/
lemma measurable_ratioPilot (D : GridDesign d J) (η : ℝ) (N : ℕ) : Measurable (C5b.ratioPilot D η N) := by
  unfold C5b.ratioPilot
  refine Measurable.const_mul (Finset.measurable_sum _ fun m _ => ?_) _
  exact Real.measurable_log.comp
    (((Complex.continuous_normSq.comp (continuous_coefVal _)).measurable).div
      ((Complex.continuous_normSq.comp (continuous_coefVal _)).measurable))

/-! ### The link and the abstract pilot bound -/

/-- The local scale `Δₙ⁻¹(v - ϑ₀)`. -/
def scaledV (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (n : ℕ) (v : P3Vec q) : P3Vec q :=
  WithLp.toLp 2 fun a => (Δ n a)⁻¹ * (v.ofLp a - ϑ0.ofLp a)

/-- **The link condition for 5(b)**: companion coordinates `x = (μᶜ₀, μ₁, …, μ_J, β)` within `K` of the truth `θ₀`
in the normed scale `D^{e 1/2}` (diagonal `Dg n`) are mapped by `gₙ` to a local-scale error at most `K'`. -/
def LinkOK5b (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (Dg : ℕ → Fin (J + 2) → ℝ) (θ0 : Fin (J + 2) → ℝ)
    (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q) : Prop :=
  ∀ K : ℝ, ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ x : Fin (J + 2) → ℝ,
    (∀ j, |Real.sqrt (Dg n j) * (x j - θ0 j)| ≤ K) → ‖scaledV Δ ϑ0 n (g n x)‖ ≤ K'

/-- **`LinkOK5b` split into a pure link bound and an information rate**: if `gₙ` maps companion coordinates within
`K` rates `rₙⱼ` of the truth to a local-scale error at most `K'`, and the companion information diagonal satisfies
`√(D^e_{n,jj}) rₙⱼ ≥ c > 0` eventually, then `LinkOK5b` holds. -/
theorem linkOK5b_of_rates {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {Dg : ℕ → Fin (J + 2) → ℝ} {θ0 : Fin (J + 2) → ℝ}
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q} (rt : ℕ → Fin (J + 2) → ℝ) {c : ℝ} (hc : 0 < c)
    (hD : ∀ᶠ n in atTop, ∀ j, 0 ≤ rt n j ∧ c ≤ Real.sqrt (Dg n j) * rt n j)
    (hlink : ∀ K : ℝ, ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ x : Fin (J + 2) → ℝ,
      (∀ j, |x j - θ0 j| ≤ K * rt n j) → ‖scaledV Δ ϑ0 n (g n x)‖ ≤ K') :
    LinkOK5b Δ ϑ0 Dg θ0 g := by
  intro K
  obtain ⟨K', hK'⟩ := hlink (K / c)
  refine ⟨K', (hD.and hK').mono fun n ⟨hn, hL⟩ x hx => hL x fun j => ?_⟩
  obtain ⟨hr, hcj⟩ := hn j
  have e1 : |x j - θ0 j| * Real.sqrt (Dg n j) ≤ K := by
    have := hx j
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    linarith [mul_comm (|x j - θ0 j|) (Real.sqrt (Dg n j))]
  have e2 : |x j - θ0 j| * c ≤ K * rt n j :=
    calc |x j - θ0 j| * c ≤ |x j - θ0 j| * (Real.sqrt (Dg n j) * rt n j) :=
          mul_le_mul_of_nonneg_left hcj (abs_nonneg _)
      _ = (|x j - θ0 j| * Real.sqrt (Dg n j)) * rt n j := by ring
      _ ≤ K * rt n j := mul_le_mul_of_nonneg_right e1 hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact e2

/-- The 5(b) pilot: the re-centred one-step output `(μ̂ᶜ₀, μ̂₁, …, μ̂_J, β̂)` from the ratio pilot `β̃`, mapped by the
link and put in the local scale. -/
def pilot5b (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (β η : ℝ) (Δ : ℕ → Fin q → ℝ)
    (ϑ0 : P3Vec q) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q) (n : ℕ) (y : Fin (D.n n) → ℝ) : P3Vec q :=
  scaledV Δ ϑ0 n (g n (C5b.thetaHatC D bβ n β (C5b.ratioPilot D η n y) y))

lemma abs_coord_le_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) : |x.ofLp j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  rwa [Real.norm_eq_abs] at this

/-- **The 5(b) pilot is `O_P(1)`** (abstract form): if the data `ξ_N` have the companion law `N(0, D.S f N)` under
`P`, then `Thm5b'` (its CLT (3) at the ratio pilot, which satisfies the pilot condition by (4)) and the link make
`Δₙ⁻¹(gₙ(μ̂ᶜ₀, μ̂₁, …, β̂) - ϑ₀)` bounded in probability. -/
theorem pilot5b_OP {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : C5b.Thm5b' D bβ eβ ℓ f μ β γ γR lo hi) (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaper (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P)
    {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg : LinkOK5b Δ ϑ0 (fun n => GaussianLean.gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β) g) :
    P3OP P (fun n ω => pilot5b D bβ β η Δ ϑ0 g n (ξ n ω).ofLp) := by
  obtain ⟨-, -, h3, h4⟩ := h5 hreg Mc hD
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

/-! ### The centred model with nuisance (`centNuisCov`) -/

section cent

open GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The truth density `f_{ϑ₀,η₀} = exp L_{η₀}(ϑ₀,·)` on `Freq d` (the companion's `f`). -/
def centFC (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (η0 : P3Vec r) (x₀ : Jet p) : Freq d → ℝ :=
  fun ω => Real.exp (L η0 x₀ (WithLp.ofLp ω))

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- At the truth, every stage of the centred slice at `η₀` has density `exp L_{η₀}(ϑ₀,·) = gE(centFC)`. -/
lemma centSlice_fθ_zero (n : ℕ) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).fθ n
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ϑ0 =
      CompanionLoc.gE (centFC L η0 x₀) := by
  funext y
  show Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) (ofJet x₀)) y) = _
  rw [cnH_of_mem hH.η0_mem, cent_ofJet]
  simp only [CompanionLoc.gE, CompanionLoc.fsym, centFC, WithLp.ofLp_neg]
  rw [(hH.E η0 hH.η0_mem).even x₀ hx₀ y]
  ring

/-- **The centred model's stage data have the companion law** `N(0, D.S f n)`, `f = exp L_{η₀}(ϑ₀,·)`, under
`P_{ϑ₀,η₀}` (any atoms), for the companion design on the same grid. -/
theorem centNuisCov_hasLaw_companion {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaper (gridDes h N m Lc K₀ cc χ b) (centFC L η0 x₀) μ e β γc γR)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ b).n n))))
      (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ b).S (centFC L η0 x₀) n))
      (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0) :=
  by
  set C := centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hS : M.toFoldCov.Sig n 0 η0 = (gridDes M.h M.N M.m Lc K₀ cc χ b).S (centFC L η0 x₀) n :=
    P3FoldModelN.sig_eq_gridDes (centSlice_fθ_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) Mc n η0
  have h0 : C.toCovData.Sig n 0 C.toCovData.η0 = C.Sig n 0 η0 := rfl
  have h1 : C.toCovData.Sig n 0 C.toCovData.η0 = M.toFoldCov.Sig n 0 η0 :=
    h0.trans (centNuisCov_Sig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0)
  exact P3CovData.hasLaw_stage_of_sig C.toCovData A n (h1.trans hS)

/-- **The 5(b) pilot on the centred model**: `Δₙ⁻¹(gₙ(μ̂ᶜ₀, μ̂₁, …, μ̂_J, β̂) - ϑ₀ᶜ)` from the stage-`n` data, the
companion one-step estimator started at the gridded ratio pilot (companion design on the same grid). -/
def centPilot5b (x₀ : Jet p) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (β η : ℝ)
    (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)) (n : ℕ) (ω : ∀ n, Fin (N n) → ℝ) : P3Vec (p + 2) :=
  pilot5b (gridDes h N m Lc K₀ cc χ (bβ β)) bβ β η Δ (ofJet x₀) g n (ω n)

lemma centPilot5b_stage {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ : ℝ → Fin (J + 1) → Freq d → ℝ} {β η : ℝ}
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)} :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.IsStageStat
      (centPilot5b x₀ N Δ h m Lc K₀ cc χ bβ β η g) :=
  fun n ω ω' hω => by simp only [centPilot5b, hω]

/-- **The 5(b) pilot is `O_P(1)` under `P_{ϑ₀,η₀}` of the centred model** (any atoms), from `Thm5b'` for the
companion design on the grid with `f = exp L_{η₀}(ϑ₀,·)`, the companion's conditions, the paper's tuning range for
`η`, and the link. -/
theorem centPilot5b_OP {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : C5b.Thm5b' (gridDes h N m Lc K₀ cc χ (bβ β)) bβ eβ ℓ (centFC L η0 x₀) μ β γc γR lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaper (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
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
      (centPilot5b x₀ N Δ h m Lc K₀ cc χ bβ β η g) :=
  by
  set C := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData
  have hξ := centNuisCov_hasLaw_companion hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Mc A
  have key := pilot5b_OP h5 hreg Mc hD hη1 hη2 ((C.toModel A).QM (C.toModel A).η0) _ hξ hg
  exact key

end cent

/-! ### Main-text `thm:grid`(c)(b) with the companion 5(b) pilot -/

section unknown5b

open Set GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`(c)(b) with the pilot of companion Theorem 5(b)**: the unknown-smoothness one-step clause
of `grid_paper_F_unknown` (centred coordinates, working nuisance `η* ∈ H`, exact or Whittle information, efficient
under every `η ∈ H`) with the pilot `Δₙ⁻¹(gₙ(μ̂ᶜ₀, μ̂₁, …, μ̂_J, β̂) - ϑ₀ᶜ)`, where `(μ̂ᶜ₀, …, β̂)` is the companion's
unknown-smoothness one-step estimator started at the gridded ratio pilot, computed from the stage-`n` grid data. The
pilot hypotheses (`P3OP` under `P_{ϑ₀,η₀}`, `IsStageStat`) are discharged (`centPilot5b_OP`, `centPilot5b_stage`).
Kept: companion Theorem 5(b) itself (`h5 : Thm5b'`, a hypothesis until it is proved), "the conditions of [companion]
Theorem 5" for the truth density `f = exp L_{η₀}(ϑ₀,·)` on the same grid (`RegC2`, `GridModelPaper` at the true
`β`, `AssD`), the ratio-pilot tuning `d/(8β) < η < min(1/2, 1 - d/(4 min(γ₁,2)))`, and the link `g` from the
companion coordinates to the centred jet (`LinkOK5b`). -/
theorem grid_paper_F_unknown_companion5b (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    -- companion Theorem 5(b) and its conditions, for the truth density on the same grid
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h5 : C5b.Thm5b' (gridDes h N m Lc K₀ cc χ (bβ β)) bβ eβ ℓ (centFC L η0 x₀) μ β γc γR lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaper (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    -- the link from the companion coordinates to the centred jet
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
        A).2.2 (centPilot5b x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η g) Ihat T
        (centPilot5b_OP hH hU hUc hx₀ N _ noise h m _ hh hh1 hm h5 hreg Mc hD hη1 hη2 hg A)
        (centPilot5b_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)) :=
  fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
        A).2.2 (centPilot5b x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η g) Ihat T
        (centPilot5b_OP hH hU hUc hx₀ N _ noise h m _ hh hh1 hm h5 hreg Mc hD hη1 hη2 hg A)
        (centPilot5b_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)

end unknown5b

end MLEJets.Bridge
