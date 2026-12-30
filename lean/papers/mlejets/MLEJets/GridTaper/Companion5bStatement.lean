import MLEJets.GridTaper.CompanionBoundaryJ
import Microergodic.PilotCondition
/-!
# Companion Theorem 5(b) (unknown smoothness on the grid): the statement

(companion paper: `main_aos_flat.tex`, Section 3.3 "Unknown smoothness" (Assumption 4 = `ass:D`, the one-step
estimator, the ratio pilot), Section 3.4 "Observations on a grid" (`Ψ^L_0`, `L_c`, Theorem 5(b));
`supplement_aos_flat.tex`, Sections `app:unknownbeta` ("The estimator", Proposition `prop:onestep`) and `app:gridbeta`.)

This file only fixes the objects and states Theorem 5(b) as a `def … : Prop` (`Thm5b`); nothing is proved here.

## Objects
* `AssD`: Assumption 4 (smoothness dependence) for a basis family `β' ↦ b_j(·; β')` on an open interval
  `(lo, hi) ∋ β`, with direction functions `e_i(·; β')` and the even `C²` functions `ℓ_j(·; β')` on the sphere.
* `Bh`, `dBh`: the gridded bases `B^h_j(k; β')` and their `β`-derivatives `∂_β B^h_j(k; β')` (literally the derivative
  of `β' ↦ B^h_j(k; β')`).
* The estimator ("The estimator", `app:unknownbeta`, with the gridded coefficients and bases): `μ̃ = μ̂^h_N` at `β̃`
  (`muTilde`), `m_k(θ') = ∑_j μ'_j B^h_j(k;β')/B^h_0(k;β̃)`, `Z_k = |X^h_k|²/B^h_0(k;β̃)`, and one Gauss–Newton step
  `θ̂ = θ̃ + 𝓗(θ̃)⁻¹ ∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}` (`gnStep`); `μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂-β) log N` (`thetaHatC`).
* The regressors at the truth: `a^h_j` and `λ^h_N = λ^h + 2μ_0 log N`, `λ^h = ∑_j μ_j ∂_βB^h_j/B^h_0` (`aE`); `D^e_N`
  is the diagonal of their Gram matrix.
* The limit objects: `Ψ^L_0`, `L_c`, `Φ_β(u) = -{2 log(|u|/cπ) - L_c(u)}`, `G_{e,c}` (`gridGec`).
* The gridded ratio pilot over `{k ∈ Λ⁺ : M/4 < |k| ≤ M/2}`, `M = ⌊h^{-(1-η)}⌋` (`ratioPilot`).

`N = N_h = cπ/h` is the real cutoff (`Nh`); the sequence index of the experiment is a separate `N : ℕ`, as in the
formalization of Theorem 5(a) (`thm_grid_a_J_full`).

The hypothesis "the assumptions of Theorem 4" is, on the grid, the model of Theorem 5(a) at the true `β`
(`GridModelPaper` for the design with basis `b(·; β)`) together with `AssD`. The pilot is a measurable function of the
data (it is a statistic; measurability is needed for the convergence in distribution of `θ̂` to make sense).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### Small helpers -/

/-- The design `D` with its basis replaced by `b` (same taper, grid, cutoffs). -/
def withBasis (D : GridDesign d J) (b : Fin (J + 1) → Freq d → ℝ) : GridDesign d J := { D with b := b }

/-- Append the smoothness coordinate: `(v_0, …, v_J, x)`. -/
def snoc (v : Fin (J + 1) → ℝ) (x : ℝ) : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) v x

/-- The real frequency cutoff `N = N_h = cπ/h`. -/
def Nh (D : GridDesign d J) (N : ℕ) : ℝ := D.c * π / D.h N

/-- The `0`-homogeneous extension `ω ↦ ℓ(ω/|ω|)` of a function on the sphere. -/
def dirExt (ℓ : Freq d → ℝ) : Freq d → ℝ := fun ω => ℓ (‖ω‖⁻¹ • ω)

/-! ### Assumption 4 (`ass:D`) -/

/-- **Assumption 4 (smoothness dependence)**, for the basis family `bβ β' j = b_j(·; β')`, direction functions
`eβ β' i = e_i(·; β')` and `ℓ β' j = ℓ_j(·; β')`, on the open interval `𝓑 = (lo, hi)` containing the true `β`.
"Constants uniform on compact subsets of `𝓑`" is spelled out for each bound. -/
structure AssD (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (lo hi β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) :
    Prop where
  /-- `𝓑 = (lo, hi)` contains the true value -/
  mem : lo < β ∧ β < hi
  /-- for each `β' ∈ 𝓑` the basis satisfies Assumption 3 with exponent `2β'` -/
  assC : ∀ β' ∈ Set.Ioo lo hi, AssC (bβ β') (eβ β') β' γ γR
  /-- the constants of Assumption 3 are uniform on compact subsets of `𝓑` -/
  assC_unif : ∀ K ⊆ Set.Ioo lo hi, IsCompact K → ∃ M c₁ c₂ C : ℝ, 0 < c₁ ∧ ∀ β' ∈ K,
    (∀ j ω, |bβ β' j ω| ≤ M) ∧
    (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β')) ≤ bβ β' 0 ω ∧ bβ β' 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β'))) ∧
    (∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |eβ β' i y| ≤ M) ∧ (∀ y ∈ sphere (0 : Freq d) 1, c₁ ≤ eβ β' 0 y) ∧
    ∃ T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
      ∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => bβ β' j ω - ∑ i, T j i * jetTerm (eβ β' i) (2 * β' + γ i) ω) ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + γR) - k)
  /-- `ℓ_j(·; β') ∈ C²(S^{d-1})` (as the `C²` regularity of its `0`-homogeneous extension off the origin) -/
  ell_C2 : ∀ β' ∈ Set.Ioo lo hi, ∀ j, ContDiffOn ℝ 2 (dirExt (ℓ β' j)) {ω | ω ≠ 0}
  /-- `ℓ_j` is even -/
  ell_even : ∀ β' j y, ℓ β' j (-y) = ℓ β' j y
  /-- `‖ℓ_j(·; β')‖_{C²}` is locally uniform in `β'` -/
  ell_unif : ∀ K ⊆ Set.Ioo lo hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ j, ∀ a ≤ 2,
    ∀ y ∈ sphere (0 : Freq d) 1, ‖iteratedFDeriv ℝ a (dirExt (ℓ β' j)) y‖ ≤ C
  /-- `β ↦ b_j(ω; β)` is `C³` -/
  smooth_beta : ∀ j ω, ContDiffOn ℝ 3 (fun β' => bβ β' j ω) (Set.Ioo lo hi)
  /-- `∂^r_β b_j`, `r ≤ 3`, are bounded on `ℝ^d`, locally uniformly in `β` -/
  deriv_bdd : ∀ K ⊆ Set.Ioo lo hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ j ω,
    |iteratedDeriv r (fun β'' => bβ β'' j ω) β'| ≤ C
  /-- `|∂^a_ω ∂^r_β b_j(ω)| ≤ C|ω|^{-2β-γ_j-|a|}(1+log|ω|)^r` for `|ω| ≥ 1`, `|a| ≤ 2`, `r ≤ 3` -/
  deriv_symbol : ∀ K ⊆ Set.Ioo lo hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ a ≤ 2, ∀ j,
    ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ a (fun ω => iteratedDeriv r (fun β'' => bβ β'' j ω) β') ω‖ ≤
        C * ‖ω‖ ^ (-(2 * β' + γ j) - a) * (1 + Real.log ‖ω‖) ^ r
  /-- `∂_β b_j = {-2 log|ω| + ℓ_j(ω/|ω|)} b_j + e_{j,1}` with
  `|∂^a_ω e_{j,1}| ≤ C|ω|^{-2β-γ_j-2-|a|}(1+log|ω|)` for `|ω| ≥ 1`, `|a| ≤ 2` -/
  log_expansion : ∀ K ⊆ Set.Ioo lo hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ a ≤ 2, ∀ j,
    ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ a (fun ω => deriv (fun β'' => bβ β'' j ω) β' -
          (-2 * Real.log ‖ω‖ + dirExt (ℓ β' j) ω) * bβ β' j ω) ω‖ ≤
        C * ‖ω‖ ^ (-(2 * β' + γ j) - 2 - a) * (1 + Real.log ‖ω‖)

/-! ### Gridded bases and the one-step estimator -/

section Estimator

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ)

/-- The gridded basis `B^h_j(k; β')` (quadratic form of `X^h_k` under `b_j(·; β')`), `k = (2π/L)m`. -/
def Bh (N : ℕ) (β' : ℝ) (j : Fin (J + 1)) (m : Fin d → ℤ) : ℝ :=
  gridB (bβ β' j) D.χ (D.h N) (D.t N) (freqPt D.L m)

/-- `∂_β B^h_j(k; β')`. -/
def dBh (N : ℕ) (β' : ℝ) (j : Fin (J + 1)) (m : Fin d → ℤ) : ℝ :=
  deriv (fun β'' => Bh D bβ N β'' j m) β'

/-- `μ̃`: the estimator of Section 3.1 (gridded, `μ̂^h_N`) computed with the basis at `β̃`. -/
def muTilde (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 1) → ℝ := (withBasis D (bβ βt)).est N y

/-- `Z_k = |X^h_k|²/B^h_0(k; β̃)`. -/
def Zk (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ) : ℝ :=
  Complex.normSq (coefVal (D.w N m) y) / Bh D bβ N βt 0 m

/-- `m_k(θ') = ∑_j μ'_j B^h_j(k; β')/B^h_0(k; β̃)`. -/
def mk (N : ℕ) (βt : ℝ) (μ' : Fin (J + 1) → ℝ) (β' : ℝ) (m : Fin d → ℤ) : ℝ :=
  ∑ j, μ' j * Bh D bβ N β' j m / Bh D bβ N βt 0 m

/-- `∇m_k(θ̃)` at `θ̃ = (μ̃, β̃)`: `(B^h_j(k;β̃)/B^h_0(k;β̃))_j` and `∑_j μ̃_j ∂_βB^h_j(k;β̃)/B^h_0(k;β̃)`. -/
def gradm (N : ℕ) (μt : Fin (J + 1) → ℝ) (βt : ℝ) (m : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  snoc (fun j => Bh D bβ N βt j m / Bh D bβ N βt 0 m) (∑ j, μt j * dBh D bβ N βt j m / Bh D bβ N βt 0 m)

/-- **The one-step estimator** `θ̂ = θ̃ + 𝓗(θ̃)⁻¹ ∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}`, `𝓗 = ∑_k ∇m_k∇m_kᵀ`, from the pilot
value `β̃ = βt`. Coordinates `0, …, J` are `μ̂`, the last one is `β̂`. -/
def gnStep (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  snoc (muTilde D bβ N βt y) βt +
    (gramOn (D.K N) (gradm D bβ N (muTilde D bβ N βt y) βt))⁻¹ *ᵥ
      ∑ m ∈ D.K N, (Zk D bβ N βt y m - mk D bβ N βt (muTilde D bβ N βt y) βt m) •
        gradm D bβ N (muTilde D bβ N βt y) βt m

/-- The re-centred output `(μ̂^c_0, μ̂_1, …, μ̂_J, β̂)`, `μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂ - β) log N` (`β` the true value). -/
def thetaHatC (N : ℕ) (β βt : ℝ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  Function.update (gnStep D bβ N βt y) 0
    (gnStep D bβ N βt y 0 - 2 * gnStep D bβ N βt y 0 * (gnStep D bβ N βt y (Fin.last _) - β) * Real.log (Nh D N))

/-- `λ^h(k) = ∑_j μ_j ∂_βB^h_j(k;β)/B^h_0(k;β)` at the truth. -/
def lamh (N : ℕ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (m : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * dBh D bβ N β j m / Bh D bβ N β 0 m

/-- The extended regressors at the truth: `(a^h_0, …, a^h_J, λ^h_N)`, `λ^h_N = λ^h + 2μ_0 log N`. -/
def aE (N : ℕ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (m : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  snoc ((withBasis D (bβ β)).a N m) (lamh D bβ N μ β m + 2 * μ 0 * Real.log (Nh D N))

end Estimator

/-! ### Limit objects -/

/-- `y_p = (u + 2πp)/|u + 2πp|`. -/
def yP (u : Freq d) (p : Fin d → ℤ) : Freq d :=
  ‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)

/-- `Ψ^L_0(u) = ∑_{p≠0} {ℓ_0(y_p) - 2 log(|u+2πp|/|u|)} e_0(y_p) |u+2πp|^{-2β}`. -/
def aliasSumL (e ℓ : Freq d → ℝ) (β : ℝ) (u : Freq d) : ℝ :=
  ∑' p : {p : Fin d → ℤ // p ≠ 0},
    (ℓ (yP u p) - 2 * Real.log (‖u + latticePt d (2 * π) p‖ / ‖u‖)) * e (yP u p) *
      ‖u + latticePt d (2 * π) p‖ ^ (-(2 * β))

/-- `L_c(u) = {ℓ_0(û)e_0(û) + |u|^{2β}Ψ^L_0(u)} / {e_0(û) + |u|^{2β}Ψ_0(u)}`. -/
def Lc (e ℓ : Freq d → ℝ) (β : ℝ) (u : Freq d) : ℝ :=
  (ℓ (‖u‖⁻¹ • u) * e (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSumL e ℓ β u) /
    (e (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum e (2 * β) u)

/-- `Φ_β(u) = -{2 log(|u|/cπ) - L_c(u)}`. -/
def PhiB (e ℓ : Freq d → ℝ) (β c : ℝ) (u : Freq d) : ℝ := -(2 * Real.log (‖u‖ / (c * π)) - Lc e ℓ β u)

/-- The extended family `(Φ_0, …, Φ_J, Φ_β)`, `Φ_i(u) = |u|^{-γ_i}g_i(u)`. -/
def PhiE (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ) :
    Fin (J + 2) → Freq d → ℝ :=
  Fin.snoc (α := fun _ => Freq d → ℝ) (PhiG e β γ) (PhiB (e 0) ℓ0 β c)

/-- The boundary coordinates (`γ_j = d/2`); the `β`-coordinate is not one. -/
def bdry (γ : Fin (J + 1) → ℝ) : Fin (J + 2) → Prop :=
  Fin.snoc (α := fun _ => Prop) (fun j => γ j = (d : ℝ) / 2) False

open Classical in
/-- **`G_{e,c}`**: the normalized Gram matrix in `L²({|u| ≤ cπ})` of `Φ_i` (`γ_i < d/2`) and `Φ_β`, with a unit
diagonal block for a boundary coordinate. -/
def gridGec (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := fun i j =>
  if bdry (d := d) γ i ∨ bdry (d := d) γ j then (if i = j then 1 else 0) else
    (∫ u in closedBall (0 : Freq d) (c * π), PhiE e ℓ0 β γ c i u * PhiE e ℓ0 β γ c j u) /
      Real.sqrt ((∫ u in closedBall (0 : Freq d) (c * π), PhiE e ℓ0 β γ c i u ^ 2) *
        (∫ u in closedBall (0 : Freq d) (c * π), PhiE e ℓ0 β γ c j u ^ 2))

/-! ### The gridded ratio pilot -/

/-- `M = ⌊h^{-(1-η)}⌋`. -/
def Mpil (D : GridDesign d J) (η : ℝ) (N : ℕ) : ℕ := ⌊D.h N ^ (-(1 - η))⌋₊

/-- `𝓡''_M = {k ∈ Λ⁺ : M/4 < |k| ≤ M/2}`. -/
def ratioSet (D : GridDesign d J) (η : ℝ) (N : ℕ) : Finset (Fin d → ℤ) :=
  (freqSet d D.L 0 ((Mpil D η N : ℝ) / 2)).filter fun m => (Mpil D η N : ℝ) / 4 < ‖freqPt D.L m‖

/-- **The gridded ratio pilot** `β̃ = -(2 log 2)⁻¹ (#𝓡''_M)⁻¹ ∑_{k ∈ 𝓡''_M} log(|X^h_{2k}|²/|X^h_k|²)`. -/
def ratioPilot (D : GridDesign d J) (η : ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) : ℝ :=
  -(2 * Real.log 2)⁻¹ * ((ratioSet D η N).card : ℝ)⁻¹ *
    ∑ m ∈ ratioSet D η N,
      Real.log (Complex.normSq (coefVal (D.w N (2 • m)) y) / Complex.normSq (coefVal (D.w N m) y))

/-- `γ_1`, read as `γ_{J+1}` when `J = 0`. -/
def gam1 (γ : Fin (J + 1) → ℝ) (γR : ℝ) : ℝ := if J = 0 then γR else γ 1

/-- The pilot rate `h^{d/4} {log(1/h)}^{-3/2}`. -/
def pilotRateH (D : GridDesign d J) (N : ℕ) : ℝ := D.h N ^ ((d : ℝ) / 4) * Real.log (1 / D.h N) ^ (-(3 / 2 : ℝ))

/-! ### The statement -/

/-- **Companion Theorem 5(b)** (unknown smoothness, gridded data). Under the assumptions of Theorem 4 on the grid
(the model of Theorem 5(a) at the true `β`, and Assumption 4):
1. `G_{e,c}` is positive definite;
2. `D^e_{N,ββ} ∼ μ_0² ½ (L/2πh)^d ∫_{|u| ≤ cπ} {2 log(|u|/cπ) - L_c(u)}² du`;
3. for every pilot (a statistic) with `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`,
   `D^{e 1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ_0²κ_χ G_{e,c}⁻¹)`;
4. the gridded ratio pilot satisfies the pilot condition whenever
   `d/(8β) < η < min(1/2, 1 - d/(4 min(γ_1, 2)))`. -/
def Thm5b (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR lo hi : ℝ) : Prop :=
  GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR → AssD bβ eβ ℓ lo hi β γ γR →
    (gridGec (eβ β) (ℓ β 0) β γ D.c).PosDef ∧
    Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) /
        (μ 0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ d *
          ∫ u in closedBall (0 : Freq d) (D.c * π),
            (2 * Real.log (‖u‖ / (D.c * π)) - Lc (eβ β 0) (ℓ β 0) β u) ^ 2)) atTop (𝓝 1) ∧
    (∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)]
      (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
      (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
      ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
      AsymptoticStats.IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
      ∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') [IsProbabilityMeasure P']
        (Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))),
        HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹)) P' →
        TendstoInDistribution
          (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
            (WithLp.toLp 2 (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) - WithLp.toLp 2 (snoc μ β)))
          atTop Y P P') ∧
    (∀ η : ℝ, (d : ℝ) / (8 * β) < η → η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)) →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        AsymptoticStats.IsLittleOP P atTop (fun N ω => ratioPilot D η N (ξ N ω).ofLp - β) (pilotRateH D))

end Microergodic.C5b

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### Basic facts on the limit objects -/

lemma bdry_castSucc (γ : Fin (J + 1) → ℝ) (i : Fin (J + 1)) :
    bdry (d := d) γ i.castSucc ↔ γ i = (d : ℝ) / 2 := by
  simp [bdry]

lemma bdry_last (γ : Fin (J + 1) → ℝ) : ¬ bdry (d := d) γ (Fin.last (J + 1)) := by
  simp [bdry]

lemma PhiE_castSucc (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ)
    (i : Fin (J + 1)) : PhiE e ℓ0 β γ c i.castSucc = PhiG e β γ i := by
  simp [PhiE]

lemma PhiE_last (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ) :
    PhiE e ℓ0 β γ c (Fin.last (J + 1)) = PhiB (e 0) ℓ0 β c := by
  simp [PhiE]

/-- The `(μ, μ)` block of `G_{e,c}` is `G_c` of Theorem 5(a). -/
theorem gridGec_castSucc (hd : 0 < d) (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (c : ℝ) (i j : Fin (J + 1)) :
    gridGec e ℓ0 β γ c i.castSucc j.castSucc = gridGc e β γ c i j := by
  classical
  have I1 : (∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u * PhiG e β γ j u) =
      ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(γ i + γ j)) * gDir e β γ i u * gDir e β γ j u := by
    refine MeasureTheory.setIntegral_congr_ae measurableSet_closedBall ?_
    filter_upwards [ae_ne_zero_freq hd] with u hu _
    simp only [PhiG]
    rw [neg_add, Real.rpow_add (norm_pos_iff.2 hu)]; ring
  have I2 : ∀ k, (∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ k u ^ 2) =
      ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ k)) * gDir e β γ k u ^ 2 := by
    intro k
    refine MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun u _ => ?_
    simp only [PhiG]
    have hsq : ‖u‖ ^ (-(2 * γ k)) = (‖u‖ ^ (-γ k)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    rw [hsq]; ring
  simp only [gridGec, gridGc, bdry_castSucc, PhiE_castSucc, Fin.castSucc_inj]
  rw [I1, I2 i, I2 j]

/-- The boundary rows: `(G_{e,c})_{iβ} = 0` when `γ_i = d/2`. -/
theorem gridGec_bdry_last (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (c : ℝ) (i : Fin (J + 1)) (hi : γ i = (d : ℝ) / 2) :
    gridGec e ℓ0 β γ c i.castSucc (Fin.last (J + 1)) = 0 := by
  classical
  have : i.castSucc ≠ Fin.last (J + 1) := Fin.castSucc_ne_last i
  simp [gridGec, (bdry_castSucc γ i).2 hi, this]

/-- `(G_{e,c})_{ββ} = 1` (when `‖Φ_β‖ ≠ 0`). -/
theorem gridGec_last_last (e : Fin (J + 1) → Freq d → ℝ) (ℓ0 : Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (c : ℝ) (hpos : (∫ u in closedBall (0 : Freq d) (c * π), PhiB (e 0) ℓ0 β c u ^ 2) ≠ 0) :
    gridGec e ℓ0 β γ c (Fin.last (J + 1)) (Fin.last (J + 1)) = 1 := by
  classical
  have hb := bdry_last (d := d) γ
  simp only [gridGec, hb, or_self, ite_false, PhiE_last]
  have e : (fun u => PhiB (e 0) ℓ0 β c u * PhiB (e 0) ℓ0 β c u) = fun u => PhiB (e 0) ℓ0 β c u ^ 2 := by
    funext u; ring
  rw [e, Real.sqrt_mul_self (MeasureTheory.integral_nonneg fun u => sq_nonneg _)]
  exact div_self hpos

end Microergodic.C5b
