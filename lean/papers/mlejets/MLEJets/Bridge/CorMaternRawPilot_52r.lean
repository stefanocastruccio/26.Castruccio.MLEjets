import MLEJets.Bridge.CorMaternC5bTaper_52p
import MLEJets.GridTaper.Companion5bDiagO

/-!
# `cor:matern`, `ν` unknown: the paper's raw spectral-moment pilot

Review defect P1 of `cor_matern_paper_52p`: in `matern_d3_companion5b_U_52p` and `matern_d4_companion5b_U_52p` the
pilot was `g(θ̂ᶜ)` with `θ̂ᶜ = C5b.thetaHatC … β₀ …`, whose first coordinate is the re-centred
`μ̂ᶜ₀ = μ̂₀ − 2μ̂₀(β̂ − β₀) log N_h` (true `β₀`, not affine). The paper's pilot (supp `part3.tex` l.861, l.865–866) uses
the raw companion output `μ̃₀`. Here the pilot is built from the raw output `C5b.gnStep` (no truth), mapped by a link
that is the raw-coordinate map followed by the inverse `uncent_52r β₀ h` of the paper's affine centring `cent β₀ h`
(`cent_uncent_52r`); so in raw coordinates the pilot is a statistic.

Generic part:
* `recC_52r`, `thetaHatC_eq_recC_52r`: `thetaHatC` is the re-centring of `gnStep` (definitionally).
* `LinkOK5bR_52r`: the link condition with the companion bound read through the re-centring.
* `pilotRaw5bFB_52r`, **`pilotRaw5bFB_OP_52r`**, `pilotRaw5bFB_OP_ev_52r`: the raw-output fallback pilot is `O_P(1)`.
* `centPilotRaw5bFB_52r`, `centPilotRaw5bFB_stage_52r`, `centPilotRaw5bFB_OP_evU_52r` and the clause
  **`grid_paper_F_unknown_companion5bRaw_U_52r`** (the `_51m` clause with the raw pilot).
* `uncent_52r`, `cent_uncent_52r`, the links `rawLinkD3_52r`, `rawLinkD4_52r`, the perturbation lemma
  `linkOK5bR_of_pert_52r` and the abstract link lemmas `linkOK5bR_rawD3_52r`, `linkOK5bR_rawD4_52r`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.RawPilotR52r

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open Microergodic MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d J : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Re-centring and the link condition through it -/

/-- The companion re-centring `x ↦ (x₀ − 2x₀(x_β − β)L, x₁, …, x_β)` (`β` the true value, `L = log N_h`). -/
def recC_52r (Lg : ℕ → ℝ) (β : ℝ) (n : ℕ) (x : Fin (J + 2) → ℝ) : Fin (J + 2) → ℝ :=
  Function.update x 0 (x 0 - 2 * x 0 * (x (Fin.last _) - β) * Lg n)

lemma thetaHatC_eq_recC_52r (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (n : ℕ) (β βt : ℝ)
    (y : Fin (D.n n) → ℝ) :
    C5b.thetaHatC D bβ n β βt y = recC_52r (fun n => Real.log (C5b.Nh D n)) β n (C5b.gnStep D bβ n βt y) := rfl

/-- **The link condition for the raw 5(b) output**: raw companion outputs `x` whose re-centring `rc n x` is within
`K` of the truth `θ₀` in the normed scale are mapped by `gₙ` to a local-scale error at most `K'`. -/
def LinkOK5bR_52r (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (Dg : ℕ → Fin (J + 2) → ℝ) (θ0 : Fin (J + 2) → ℝ)
    (rc : ℕ → (Fin (J + 2) → ℝ) → (Fin (J + 2) → ℝ)) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q) : Prop :=
  ∀ K : ℝ, ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ x : Fin (J + 2) → ℝ,
    (∀ j, |Real.sqrt (Dg n j) * (rc n x j - θ0 j)| ≤ K) → ‖scaledV Δ ϑ0 n (g n x)‖ ≤ K'

theorem LinkOK5bR_52r.shift {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {Dg : ℕ → Fin (J + 2) → ℝ}
    {θ0 : Fin (J + 2) → ℝ} {rc : ℕ → (Fin (J + 2) → ℝ) → (Fin (J + 2) → ℝ)}
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q} (H : LinkOK5bR_52r Δ ϑ0 Dg θ0 rc g) (N₀ : ℕ) :
    LinkOK5bR_52r (fun n => Δ (n + N₀)) ϑ0 (fun n => Dg (n + N₀)) θ0 (fun n => rc (n + N₀))
      (fun n => g (n + N₀)) := by
  intro K
  obtain ⟨K', hK'⟩ := H K
  exact ⟨K', (tendsto_add_atTop_nat N₀).eventually hK'⟩

/-! ### The raw fallback pilot -/

/-- **The raw fallback 5(b) pilot**: the companion one-step output (raw, not re-centred) from the ratio pilot `β̃` if
`β̃ ∈ (lo, hi)`, from `b₀` otherwise, mapped by the link `g` and put in the local scale. -/
def pilotRaw5bFB_52r (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (η lo hi b₀ : ℝ)
    (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q) (n : ℕ) (y : Fin (D.n n) → ℝ) :
    P3Vec q :=
  scaledV Δ ϑ0 n (g n (C5b.gnStep D bβ n (C5b.clampB lo hi b₀ (C5b.ratioPilot D η n y)) y))

/-- **The raw fallback 5(b) pilot is `O_P(1)`** (companion Theorem 5(b) for the fallback estimator,
`thm5bFallback`, read through the re-centring). -/
theorem pilotRaw5bFB_OP_52r {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaper (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P)
    {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg : LinkOK5bR_52r Δ ϑ0 (fun n => GaussianLean.gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β)
      (fun n => recC_52r (fun n => Real.log (C5b.Nh D n)) β n) g) :
    P3OP P (fun n ω => pilotRaw5bFB_52r D bβ η lo hi b₀ Δ ϑ0 g n (ξ n ω).ofLp) := by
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
  beta_reduce
  rw [← thetaHatC_eq_recC_52r]
  congr 1
  simp only [C5b.thetaHatC, GaussianLean.sqrtD]
  rw [← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec_diagonal]

/-- **`pilotRaw5bFB_OP_52r` with the taper meeting the grid only eventually** (tail designs `D.shift N₀`). -/
theorem pilotRaw5bFB_OP_ev_52r {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ f lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis D (bβ β)) f μ (eβ β) β γ γR) (hD : C5b.AssD bβ eβ ℓ lo hi β γ γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γ γR) 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) P)
    {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg : LinkOK5bR_52r Δ ϑ0 (fun n => GaussianLean.gramDiag (D.K n) (C5b.aE D bβ n μ β)) (C5b.snoc μ β)
      (fun n => recC_52r (fun n => Real.log (C5b.Nh D n)) β n) g) :
    P3OP P (fun n ω => pilotRaw5bFB_52r D bβ η lo hi b₀ Δ ϑ0 g n (ξ n ω).ofLp) := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis (D.shift N₀) (bβ β)) f μ (eβ β) β γ γR := Ms
  exact P3OP_of_shift N₀ (pilotRaw5bFB_OP_52r (D := D.shift N₀) hb₀ hreg Ms' hD hη1 hη2 P (fun N => ξ (N + N₀))
    (fun N => hξ (N + N₀)) (hg.shift N₀))

section cent

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The raw fallback 5(b) pilot on the centred model.** The design's basis field `b` is not read by the estimator
(`centPilotRaw5bFB_b_52r`); the clauses pass the fallback basis `bβ b₀`. The truth enters only through the local scale
`(Δ, x₀)` and through the link `g` (where the clauses use `uncent_52r`, the inverse affine centring). -/
def centPilotRaw5bFB_52r (x₀ : Jet p) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (b : Fin (J + 1) → Freq d → ℝ)
    (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (η lo hi b₀ : ℝ) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)) (n : ℕ)
    (ω : ∀ n, Fin (N n) → ℝ) : P3Vec (p + 2) :=
  pilotRaw5bFB_52r (gridDes h N m Lc K₀ cc χ b) bβ η lo hi b₀ Δ (ofJet x₀) g n (ω n)

/-- The design's basis field is not read by the raw pilot. -/
lemma centPilotRaw5bFB_b_52r (x₀ : Jet p) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Lc K₀ cc : ℝ) (χ : Freq d → ℝ) (b b' : Fin (J + 1) → Freq d → ℝ)
    (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (η lo hi b₀ : ℝ) (g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)) :
    centPilotRaw5bFB_52r x₀ N Δ h m Lc K₀ cc χ b bβ η lo hi b₀ g =
      centPilotRaw5bFB_52r x₀ N Δ h m Lc K₀ cc χ b' bβ η lo hi b₀ g := rfl

lemma centPilotRaw5bFB_stage_52r (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ}
    {bβ : ℝ → Fin (J + 1) → Freq d → ℝ} {η lo hi b₀ : ℝ} {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)} :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.IsStageStat
      (centPilotRaw5bFB_52r x₀ N Δ h m Lc K₀ cc χ b bβ η lo hi b₀ g) :=
  fun n ω ω' hω => by simp only [centPilotRaw5bFB_52r, hω]

/-- **The raw fallback 5(b) pilot is `O_P(1)` under `P_{ϑ₀,η₀}` of the unclipped model.** -/
theorem centPilotRaw5bFB_OP_evU_52r (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5bR_52r Δ (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β)
      (fun n => recC_52r (fun n => Real.log (C5b.Nh (gridDes h N m Lc K₀ cc χ (bβ β)) n)) β n) g)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    (b : Fin (J + 1) → Freq d → ℝ) :
    P3OP (((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM
        ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).η0)
      (centPilotRaw5bFB_52r x₀ N Δ h m Lc K₀ cc χ b bβ η lo hi b₀ g) := by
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
  exact pilotRaw5bFB_OP_ev_52r hb₀ hreg Mc hD hη1 hη2 ((C.toModel A).QM (C.toModel A).η0) _ hξ hg

set_option maxHeartbeats 3200000 in
/-- **`thm:grid`(c)(b), one step from the paper's raw Thm 5(b) companion pilot (with fallback), unclipped model**:
the `_51m` clause `grid_paper_F_unknown_companion5b_U_51m` with the pilot `centPilotRaw5bFB_52r` built from the raw
companion output `gnStep` (any design basis field `b`). -/
theorem grid_paper_F_unknown_companion5bRaw_U_52r (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi)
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
    let ut := centPilotRaw5bFB_52r x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ b bβ η lo hi b₀ g
    let calU := centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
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
  have hpilot : P3OP (P.QM P.η0) ut := centPilotRaw5bFB_OP_evU_52r hH hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h)
    noise h m hΔ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A b
  have hstat : D.IsStageStat ut := fun n ω ω' hω => by simp only [ut, centPilotRaw5bFB_52r, hω]
  refine ⟨hstat, hpilot, fun es hes => ⟨fun Ihat T hIs hadm hT => ?_, fun T hT => ?_⟩⟩
  · exact grid_paper_F_unknown_onestep_U_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid hηs hG hG2 hΓ A es hes ut Ihat T hpilot hstat hIs hadm hT
  · exact grid_paper_F_unknown_onestep_U_exact_51m hH hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid hηs hG hG2 hΓ A es hes ut T hpilot hstat hT

end cent

/-! ### The inverse affine centring and the raw links -/

/-- **The inverse of the paper's affine centring `cent β₀ h`**: raw coordinates `(τ, θ, β)` ↦ centred vector
`(τ − 2(β − β₀)log(1/h), θ, β)`. -/
def uncent_52r {p : ℕ} (β₀ h : ℝ) (x : Jet p) : P3Vec (p + 2) :=
  ofJet ((x.1 - 2 * (x.2.2 - β₀) * Real.log (1 / h), x.2.1, x.2.2) : Jet p)

/-- `cent β₀ h ∘ uncent_52r β₀ h = id`: a centred pilot `uncent_52r β₀ h (statistic)` is, in the paper's raw
coordinates, that statistic. -/
@[simp] lemma cent_uncent_52r {p : ℕ} (β₀ h : ℝ) (x : Jet p) : cent β₀ h (uncent_52r β₀ h x) = x := by
  obtain ⟨a, b, c⟩ := x
  simp only [cent, uncent_52r, jetOf_ofJet]
  refine Prod.ext ?_ rfl
  simp only; ring

/-- The raw `(τ, β)` coordinates of the `d ≤ 3` pilot: `(log μ̃₀, β̃)` from the raw companion output. -/
def rawD3_52r (x : Fin (0 + 2) → ℝ) : Jet 0 := (Real.log (x 0), 0, x 1)

/-- **The `d ≤ 3` raw link**: `x ↦ uncent(log x₀, x_β)`. -/
def rawLinkD3_52r (β₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) (x : Fin (0 + 2) → ℝ) : P3Vec (0 + 2) :=
  uncent_52r β₀ (h n) (rawD3_52r x)

/-- The raw `(τ, a, β)` coordinates of the `d = 4` pilot: `(log μ̃₀, a_r − μ̃₁/(β̃μ̃₀), β̃)` (supp l.861–866). -/
def rawD4_52r (ar : ℝ) (x : Fin (1 + 2) → ℝ) : Jet 1 := (Real.log (x 0), fun _ => ar - x 1 / (x 2 * x 0), x 2)

/-- **The `d = 4` raw link**: `x ↦ uncent(log x₀, a_r − x₁/(x_β x₀), x_β)`. -/
def rawLinkD4_52r (ar β₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) (x : Fin (1 + 2) → ℝ) : P3Vec (1 + 2) :=
  uncent_52r β₀ (h n) (rawD4_52r ar x)

lemma cent_rawLinkD3_52r (β₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) (x : Fin (0 + 2) → ℝ) :
    cent β₀ (h n) (rawLinkD3_52r β₀ h n x) = rawD3_52r x := cent_uncent_52r _ _ _

lemma cent_rawLinkD4_52r (ar β₀ : ℝ) (h : ℕ → ℝ) (n : ℕ) (x : Fin (1 + 2) → ℝ) :
    cent β₀ (h n) (rawLinkD4_52r ar β₀ h n x) = rawD4_52r ar x := cent_uncent_52r _ _ _

/-! ### From `LinkOK5b` of the re-centred link to `LinkOK5bR_52r` of the raw link -/

lemma scaledV_sub_apply_52r (Δ : ℕ → Fin q → ℝ) (ϑ0 : P3Vec q) (n : ℕ) (v w : P3Vec q) (a : Fin q) :
    (scaledV Δ ϑ0 n v - scaledV Δ ϑ0 n w).ofLp a = (Δ n a)⁻¹ * (v.ofLp a - w.ofLp a) := by
  simp only [WithLp.ofLp_sub, Pi.sub_apply, scaledV_apply]; ring

/-- **Perturbation**: if the old link `g` satisfies `LinkOK5b` and the new link `g'` differs from `g ∘ rc` by a
bounded local-scale amount on the link event, then `g'` satisfies `LinkOK5bR_52r` through `rc`. -/
theorem linkOK5bR_of_pert_52r {Δ : ℕ → Fin q → ℝ} {ϑ0 : P3Vec q} {Dg : ℕ → Fin (J + 2) → ℝ}
    {θ0 : Fin (J + 2) → ℝ} {rc : ℕ → (Fin (J + 2) → ℝ) → (Fin (J + 2) → ℝ)}
    {g g' : ℕ → (Fin (J + 2) → ℝ) → P3Vec q} (hg : LinkOK5b Δ ϑ0 Dg θ0 g)
    (hp : ∀ K : ℝ, ∃ K'' : ℝ, ∀ᶠ n in atTop, ∀ x : Fin (J + 2) → ℝ,
      (∀ j, |Real.sqrt (Dg n j) * (rc n x j - θ0 j)| ≤ K) →
        ∑ a, |(Δ n a)⁻¹ * ((g' n x).ofLp a - (g n (rc n x)).ofLp a)| ≤ K'') :
    LinkOK5bR_52r Δ ϑ0 Dg θ0 rc g' := by
  intro K
  obtain ⟨K', hK'⟩ := hg K
  obtain ⟨K'', hK''⟩ := hp K
  refine ⟨K' + K'', (hK'.and hK'').mono fun n ⟨h1, h2⟩ x hx => ?_⟩
  have e : scaledV Δ ϑ0 n (g' n x) =
      scaledV Δ ϑ0 n (g n (rc n x)) + (scaledV Δ ϑ0 n (g' n x) - scaledV Δ ϑ0 n (g n (rc n x))) := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (h1 _ hx) ?_)
  refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans (le_of_eq_of_le ?_ (h2 x hx))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← scaledV_sub_apply_52r]

/-- `|log x₀ − 2δℓ_h − log(x₀ − 2x₀δL)| ≤ 2|δ||ℓ_c| + 8δ²L²` for `L = ℓ_c + ℓ_h`, `|2δL| ≤ 1/2`. -/
lemma log_pert_52r {x0 δ L lc lh : ℝ} (hL : L = lc + lh) (hu : |2 * δ * L| ≤ 1 / 2)
    (hx : x0 - 2 * x0 * δ * L ≠ 0) :
    |(Real.log x0 - 2 * δ * lh) - Real.log (x0 - 2 * x0 * δ * L)| ≤ 2 * |δ| * |lc| + 8 * δ ^ 2 * L ^ 2 := by
  set u := 2 * δ * L with hu_def
  have hfac : x0 - 2 * x0 * δ * L = x0 * (1 - u) := by rw [hu_def]; ring
  rw [hfac] at hx ⊢
  have hx0 : x0 ≠ 0 := left_ne_zero_of_mul hx
  have h1u : 1 - u ≠ 0 := right_ne_zero_of_mul hx
  rw [Real.log_mul hx0 h1u]
  have hu1 : |u| < 1 := by linarith
  have key := Real.abs_log_sub_add_sum_range_le hu1 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add, div_one] at key
  have hden : |u| ^ (1 + 1) / (1 - |u|) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg u]
  have e : Real.log x0 - 2 * δ * lh - (Real.log x0 + Real.log (1 - u)) = -(u + Real.log (1 - u)) + 2 * δ * lc := by
    rw [hu_def, hL]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have h2 : |2 * δ * lc| = 2 * |δ| * |lc| := by rw [abs_mul, abs_mul]; norm_num
  have h3 : 2 * u ^ 2 = 8 * δ ^ 2 * L ^ 2 := by rw [hu_def]; ring
  linarith [key.trans hden]

/-- From `|√D·y| ≤ K`, `c ≤ √D·r`, `r ≥ 0`, `c > 0`: `|y| ≤ (|K|/c) r`. -/
lemma abs_le_of_sqrt_52r {Dg y K c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hD : c ≤ Real.sqrt Dg * r)
    (hy : |Real.sqrt Dg * y| ≤ K) : |y| ≤ |K| / c * r := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hy
  calc |y| * c ≤ |y| * (Real.sqrt Dg * r) := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
    _ = Real.sqrt Dg * |y| * r := by ring
    _ ≤ K * r := mul_le_mul_of_nonneg_right hy hr
    _ ≤ |K| * r := mul_le_mul_of_nonneg_right (le_abs_self K) hr

lemma recC_52r_zero {J : ℕ} (Lg : ℕ → ℝ) (β : ℝ) (n : ℕ) (x : Fin (J + 2) → ℝ) :
    recC_52r Lg β n x 0 = x 0 - 2 * x 0 * (x (Fin.last _) - β) * Lg n := by
  simp [recC_52r]

lemma recC_52r_ne {J : ℕ} (Lg : ℕ → ℝ) (β : ℝ) (n : ℕ) (x : Fin (J + 2) → ℝ) {j : Fin (J + 2)} (hj : j ≠ 0) :
    recC_52r Lg β n x j = x j := by
  simp [recC_52r, Function.update_of_ne hj]

/-- `B r ≤ μ/2` and `2B r|L| ≤ 1/2` eventually. -/
lemma small_52r {r Lg : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) (hu : Tendsto (fun n => r n * |Lg n|) atTop (𝓝 0))
    (B : ℝ) {μ0 : ℝ} (hμ : 0 < μ0) :
    ∀ᶠ n in atTop, B * r n ≤ μ0 / 2 ∧ 2 * B * (r n * |Lg n|) ≤ 1 / 2 := by
  have t1 : Tendsto (fun n => B * r n) atTop (𝓝 0) := by simpa using hr0.const_mul B
  have t2 : Tendsto (fun n => 2 * B * (r n * |Lg n|)) atTop (𝓝 0) := by simpa using hu.const_mul (2 * B)
  exact (t1.eventually (ge_mem_nhds (by linarith))).and (t2.eventually (ge_mem_nhds (by norm_num)))

/-- The bound `2|δ||ℓ_c| + 8δ²L² ≤ (2B|ℓ_c| + 8B²C_L) r` from `|δ| ≤ Br`, `rL² ≤ C_L`. -/
lemma pert_bound_52r {δ L lc B r CL : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hδ : |δ| ≤ B * r) (hL2 : r * L ^ 2 ≤ CL) :
    2 * |δ| * |lc| + 8 * δ ^ 2 * L ^ 2 ≤ (2 * B * |lc| + 8 * B ^ 2 * CL) * r := by
  have h1 : 2 * |δ| * |lc| ≤ 2 * (B * r) * |lc| := by
    have := abs_nonneg lc; nlinarith
  have hδ2 : δ ^ 2 ≤ (B * r) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have h2 : 8 * δ ^ 2 * L ^ 2 ≤ 8 * (B * r) ^ 2 * L ^ 2 := by
    have := sq_nonneg L; nlinarith
  have h3 : 8 * (B * r) ^ 2 * L ^ 2 = 8 * B ^ 2 * r * (r * L ^ 2) := by ring
  have h4 : 8 * B ^ 2 * r * (r * L ^ 2) ≤ 8 * B ^ 2 * r * CL :=
    mul_le_mul_of_nonneg_left hL2 (by positivity)
  nlinarith

/-- **`LinkOK5bR_52r` for the `d ≤ 3` raw link** `x ↦ uncent(log x₀, x_β)` through the re-centring
`rc = recC_52r Lg β`, `L = ℓ_c + log(1/h)`, under the rates of `linkOK5b_log` and `r|L| → 0`, `rL² ≤ C_L`. -/
theorem linkOK5bR_rawD3_52r {Δ Dg : ℕ → Fin (0 + 2) → ℝ} {μ : Fin 1 → ℝ} {β τ₀ : ℝ} (hμ : 0 < μ 0)
    (hτ : τ₀ = Real.log (μ 0)) (r : ℕ → ℝ) (hr0 : Tendsto r atTop (𝓝 0)) {cΔ cD : ℝ} (hcΔ : 0 < cΔ)
    (hcD : 0 < cD) (hΔ : ∀ᶠ n in atTop, ∀ a, cΔ * r n ≤ Δ n a)
    (hD : ∀ᶠ n in atTop, 0 ≤ r n ∧ ∀ j, cD ≤ Real.sqrt (Dg n j) * r n)
    (h : ℕ → ℝ) (Lg : ℕ → ℝ) (lc : ℝ) (hLg : ∀ n, Lg n = lc + Real.log (1 / h n))
    (hu : Tendsto (fun n => r n * |Lg n|) atTop (𝓝 0)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hL2 : ∀ᶠ n in atTop, r n * Lg n ^ 2 ≤ CL) :
    LinkOK5bR_52r Δ (ofJet ((τ₀, 0, β) : Jet 0)) Dg (C5b.snoc μ β) (fun n => recC_52r Lg β n)
      (rawLinkD3_52r β h) := by
  refine linkOK5bR_of_pert_52r (g := fun _ => logLink (fun _ => 0) 0)
    (linkOK5b_log (κ := fun _ => 0) (z := 0) hμ (by simp [hτ]) ⟨0, 1, one_pos, fun _ _ => by simp⟩ r hr0 hcΔ hcD
      hΔ hD) ?_
  intro K
  set B := |K| / cD
  have hB : 0 ≤ B := by positivity
  set M := 2 * B * |lc| + 8 * B ^ 2 * CL
  have hM : 0 ≤ M := by positivity
  refine ⟨M / cΔ, ?_⟩
  filter_upwards [hΔ, hD, small_52r hr0 hu B hμ, hL2] with n hΔn ⟨hr, hDn⟩ ⟨hs1, hs2⟩ hL2n x hx
  have e1 : recC_52r Lg β n x 1 = x 1 := recC_52r_ne Lg β n x (by decide)
  have e0 : recC_52r Lg β n x 0 = x 0 - 2 * x 0 * (x 1 - β) * Lg n := recC_52r_zero Lg β n x
  have hx1 : |x 1 - β| ≤ B * r n := by
    have := abs_le_of_sqrt_52r hcD hr (hDn 1) (hx 1); rwa [e1, snoc_zero_apply1] at this
  have hx0 : |recC_52r Lg β n x 0 - μ 0| ≤ B * r n := by
    have := abs_le_of_sqrt_52r hcD hr (hDn 0) (hx 0); rwa [snoc_zero_apply0] at this
  have hrc : 0 < recC_52r Lg β n x 0 := by have := (abs_le.1 hx0).1; linarith
  have hu' : |2 * (x 1 - β) * Lg n| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have : |x 1 - β| * |Lg n| ≤ B * r n * |Lg n| := mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
    nlinarith
  have hlp := log_pert_52r (hLg n) hu' (by rw [← e0]; exact hrc.ne')
  have hb := pert_bound_52r (lc := lc) hB hr hx1 hL2n
  rw [Fin.sum_univ_two]
  have c0 : (rawLinkD3_52r β h n x).ofLp 0 - (logLink (fun _ => 0) 0 (recC_52r Lg β n x)).ofLp 0 =
      (Real.log (x 0) - 2 * (x 1 - β) * Real.log (1 / h n)) - Real.log (x 0 - 2 * x 0 * (x 1 - β) * Lg n) := by
    simp only [rawLinkD3_52r, uncent_52r, rawD3_52r, logLink, ofJet_zero_apply0, e0, add_zero]
  have c1 : (rawLinkD3_52r β h n x).ofLp 1 - (logLink (fun _ => 0) 0 (recC_52r Lg β n x)).ofLp 1 = 0 := by
    simp only [rawLinkD3_52r, uncent_52r, rawD3_52r, logLink, ofJet_zero_apply1, e1, sub_self]
  rw [c0, c1, mul_zero, abs_zero, add_zero]
  exact abs_inv_mul_le_of_rate hcΔ hr hM (hΔn 0) (hlp.trans hb)

/-- `(a_r − x₁/(x₂x₀)) − (a_r − x₁/(x₂(x₀ − 2x₀δL))) = 2x₁δL/(x₂(x₀ − 2x₀δL))`. -/
lemma a_pert_eq_52r {ar x0 x1 x2 δ L : ℝ} (hx2 : x2 ≠ 0) (hrc : x0 - 2 * x0 * δ * L ≠ 0) :
    (ar - x1 / (x2 * x0)) - (ar - x1 / (x2 * (x0 - 2 * x0 * δ * L))) =
      2 * x1 * δ * L / (x2 * (x0 - 2 * x0 * δ * L)) := by
  have e : x0 - 2 * x0 * δ * L = x0 * (1 - 2 * δ * L) := by ring
  rw [e] at hrc ⊢
  have hx0 : x0 ≠ 0 := left_ne_zero_of_mul hrc
  have h1 : 1 - 2 * δ * L ≠ 0 := right_ne_zero_of_mul hrc
  field_simp
  ring

open MaternC5bD4R52k in
/-- **`LinkOK5bR_52r` for the `d = 4` raw link** `x ↦ uncent(log x₀, a_r − x₁/(x_βx₀), x_β)` through the
re-centring `rc = recC_52r Lg β₀`, under the rates of `linkOK5b_linkD4_52k` and `r|L| → 0`, `rL² ≤ C_L`,
`r|L| ≤ C_L s`. -/
theorem linkOK5bR_rawD4_52r {Δ Dg : ℕ → Fin (1 + 2) → ℝ} {μ : Fin (1 + 1) → ℝ} {τ₀ a₀ β₀ ar : ℝ}
    (hμ : 0 < μ 0) (hβ : 0 < β₀) (hτ : τ₀ = Real.log (μ 0)) (ha : a₀ = ar - μ 1 / (β₀ * μ 0))
    (r s : ℕ → ℝ) (hs0 : Tendsto s atTop (𝓝 0)) {cΔ cD : ℝ} (hcΔ : 0 < cΔ) (hcD : 0 < cD)
    (hrs : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ s n)
    (hΔ : ∀ᶠ n in atTop, cΔ * r n ≤ Δ n 0 ∧ cΔ * s n ≤ Δ n 1 ∧ cΔ * r n ≤ Δ n 2)
    (hD : ∀ᶠ n in atTop, cD ≤ Real.sqrt (Dg n 0) * r n ∧ cD ≤ Real.sqrt (Dg n 1) * s n ∧
      cD ≤ Real.sqrt (Dg n 2) * r n)
    (h : ℕ → ℝ) (Lg : ℕ → ℝ) (lc : ℝ) (hLg : ∀ n, Lg n = lc + Real.log (1 / h n))
    (hu : Tendsto (fun n => r n * |Lg n|) atTop (𝓝 0)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hL2 : ∀ᶠ n in atTop, r n * Lg n ^ 2 ≤ CL) (hLs : ∀ᶠ n in atTop, r n * |Lg n| ≤ CL * s n) :
    LinkOK5bR_52r Δ (ofJet (matX0 τ₀ a₀ β₀)) Dg (C5b.snoc μ β₀) (fun n => recC_52r Lg β₀ n)
      (rawLinkD4_52r ar β₀ h) := by
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs0 (hrs.mono fun n hn => hn.1)
      (hrs.mono fun n hn => hn.2)
  refine linkOK5bR_of_pert_52r (g := fun _ => linkD4_52k ar)
    (linkOK5b_linkD4_52k hμ hβ hτ ha r s hs0 hcΔ hcD hrs hΔ hD) ?_
  intro K
  set B := |K| / cD
  have hB : 0 ≤ B := by positivity
  set M0 := 2 * B * |lc| + 8 * B ^ 2 * CL
  have hM0 : 0 ≤ M0 := by positivity
  set M1 := 8 * (|μ 1| + 1) * B * CL / (β₀ * μ 0)
  have hM1 : 0 ≤ M1 := by positivity
  refine ⟨M0 / cΔ + M1 / cΔ, ?_⟩
  have hsB : ∀ᶠ n in atTop, B * s n ≤ 1 := by
    have t1 : Tendsto (fun n => B * s n) atTop (𝓝 0) := by simpa using hs0.const_mul B
    exact t1.eventually (ge_mem_nhds one_pos)
  have hrB : ∀ᶠ n in atTop, B * r n ≤ β₀ / 2 := by
    have t1 : Tendsto (fun n => B * r n) atTop (𝓝 0) := by simpa using hr0.const_mul B
    exact t1.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hrs, hΔ, hD, small_52r hr0 hu B hμ, hL2, hLs, hsB, hrB] with n ⟨hr, hrs'⟩ ⟨hΔ0, hΔ1, hΔ2⟩
    ⟨hD0, hD1, hD2⟩ ⟨hs1, hs2⟩ hL2n hLsn hsBn hrBn x hx
  have hs : 0 ≤ s n := hr.trans hrs'
  have e2 : recC_52r Lg β₀ n x 2 = x 2 := recC_52r_ne Lg β₀ n x (by decide)
  have e1 : recC_52r Lg β₀ n x 1 = x 1 := recC_52r_ne Lg β₀ n x (by decide)
  have e0 : recC_52r Lg β₀ n x 0 = x 0 - 2 * x 0 * (x 2 - β₀) * Lg n := recC_52r_zero Lg β₀ n x
  have hx2 : |x 2 - β₀| ≤ B * r n := by
    have := abs_le_of_sqrt_52r hcD hr hD2 (hx 2); rwa [e2, snoc_one_apply2] at this
  have hx1 : |x 1 - μ 1| ≤ B * s n := by
    have := abs_le_of_sqrt_52r hcD hs hD1 (hx 1); rwa [e1, snoc_one_apply1] at this
  have hx0 : |recC_52r Lg β₀ n x 0 - μ 0| ≤ B * r n := by
    have := abs_le_of_sqrt_52r hcD hr hD0 (hx 0); rwa [snoc_one_apply0] at this
  have hrc : μ 0 / 2 ≤ recC_52r Lg β₀ n x 0 := by have := (abs_le.1 hx0).1; linarith
  have hx2lo : β₀ / 2 ≤ x 2 := by have := (abs_le.1 hx2).1; linarith
  have hx1b : |x 1| ≤ |μ 1| + 1 := by
    have := abs_sub_abs_le_abs_sub (x 1) (μ 1); linarith
  have hu' : |2 * (x 2 - β₀) * Lg n| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have : |x 2 - β₀| * |Lg n| ≤ B * r n * |Lg n| := mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)
    nlinarith
  have hrc0 : x 0 - 2 * x 0 * (x 2 - β₀) * Lg n ≠ 0 := by rw [← e0]; linarith
  have hlp := log_pert_52r (hLg n) hu' hrc0
  have hb := pert_bound_52r (lc := lc) hB hr hx2 hL2n
  rw [Fin.sum_univ_three]
  have c0 : (rawLinkD4_52r ar β₀ h n x).ofLp 0 - (linkD4_52k ar (recC_52r Lg β₀ n x)).ofLp 0 =
      (Real.log (x 0) - 2 * (x 2 - β₀) * Real.log (1 / h n)) -
        Real.log (x 0 - 2 * x 0 * (x 2 - β₀) * Lg n) := by
    simp only [rawLinkD4_52r, uncent_52r, rawD4_52r, linkD4_52k, ofJet_one_apply0, e0]
  have c1 : (rawLinkD4_52r ar β₀ h n x).ofLp 1 - (linkD4_52k ar (recC_52r Lg β₀ n x)).ofLp 1 =
      2 * x 1 * (x 2 - β₀) * Lg n / (x 2 * (x 0 - 2 * x 0 * (x 2 - β₀) * Lg n)) := by
    simp only [rawLinkD4_52r, uncent_52r, rawD4_52r, linkD4_52k, ofJet_one_apply1, e0, e1, e2]
    exact a_pert_eq_52r (by linarith) hrc0
  have c2 : (rawLinkD4_52r ar β₀ h n x).ofLp 2 - (linkD4_52k ar (recC_52r Lg β₀ n x)).ofLp 2 = 0 := by
    simp only [rawLinkD4_52r, uncent_52r, rawD4_52r, linkD4_52k, ofJet_one_apply2, e2, sub_self]
  rw [c0, c1, c2, mul_zero, abs_zero, add_zero]
  refine add_le_add (abs_inv_mul_le_of_rate hcΔ hr hM0 hΔ0 (hlp.trans hb))
    (abs_inv_mul_le_of_rate hcΔ hs hM1 hΔ1 ?_)
  -- the `a` coordinate
  rw [← e0]
  set R := recC_52r Lg β₀ n x 0
  have hRp : 0 < R := by linarith
  have hden : β₀ / 2 * (μ 0 / 2) ≤ x 2 * R :=
    mul_le_mul hx2lo hrc (by positivity) (by linarith)
  have hdp : 0 < x 2 * R := lt_of_lt_of_le (by positivity) hden
  rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  have hnum : |2 * x 1 * (x 2 - β₀) * Lg n| ≤ 2 * (|μ 1| + 1) * B * (CL * s n) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have h1 : |x 2 - β₀| * |Lg n| ≤ B * (r n * |Lg n|) := by
      have := mul_le_mul_of_nonneg_right hx2 (abs_nonneg (Lg n)); linarith
    have h2 : B * (r n * |Lg n|) ≤ B * (CL * s n) := mul_le_mul_of_nonneg_left hLsn hB
    have h3 : |x 1| * (|x 2 - β₀| * |Lg n|) ≤ (|μ 1| + 1) * (B * (CL * s n)) :=
      mul_le_mul hx1b (h1.trans h2) (by positivity) (by positivity)
    nlinarith [abs_nonneg (x 1)]
  have hfin : 2 * (|μ 1| + 1) * B * (CL * s n) = M1 * s n * (β₀ / 2 * (μ 0 / 2)) := by
    simp only [M1]; field_simp; ring
  calc |2 * x 1 * (x 2 - β₀) * Lg n| ≤ M1 * s n * (β₀ / 2 * (μ 0 / 2)) := hnum.trans hfin.le
    _ ≤ M1 * s n * (x 2 * R) := mul_le_mul_of_nonneg_left hden (by positivity)

end MLEJets.Bridge.RawPilotR52r
