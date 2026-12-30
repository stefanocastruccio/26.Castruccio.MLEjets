import Mathlib

/-!
# `lem:semiaug` (supp/semipar.tex): the assumptions, for an arbitrary parametric spectral density

A family is a function `f : (ι → ℝ) → N → E → ℝ`, `f θ η ω = f_{ϑ,η}(ω)`, with jet coordinates `ϑ : ι → ℝ`, nuisance
`η` in a normed space `N`, frequency `ω ∈ E = ℝ^d`. Every jet coordinate has a kind (`JetKind`): the log-scale `τ`, a
coordinate `θ_j` of order `γ_j`, or the smoothness `β`. Partial derivatives are Mathlib's `lineDeriv`:
`Dj a F = ∂F/∂ϑ_a`, `Dn v F` = derivative of `F` in the nuisance direction `v`; bounds in `η` are for every direction,
relative to `‖v‖`. Nothing here refers to data, designs or likelihoods.

| paper | Lean |
|---|---|
| `w_γ(ω) = (1+|ω|)^{-γ}` | `w γ ω` |
| `ass:ellip` | `EvenCont`, `TwoSided` (in `AssEllipScore`) |
| `ass:score`(a) = `ass:scorebounds` | `ScoreBounds` (on `U × H'`), `ScoreGrad` (`ω`-gradients), `ScoreGrad2` (`ω`-gradients of the second derivatives) |
| `ass:A`, `ass:B` | `AssA`, `AssB` |
| `ass:E`, `ass:F` | `AssE`, `AssF` |
| `ass:H`(i) | `AssHi` |
| `ass:J`(i), (ii) | `AssJ12` |
| `ass:K`(i) | `AssKi` |
| `ass:nlbeta`(i) | `AssNlBetai` |
-/

set_option autoImplicit false

noncomputable section

open Set

namespace MLEJets.SemiAug56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `w_γ(ω) = (1 + |ω|)^{-γ}`. -/
def w (γ : ℝ) (ω : E) : ℝ := (1 + ‖ω‖) ^ (-γ)

/-- The kinds of jet coordinates: log-scale `τ`, `θ_j` of order `γ_j`, smoothness `β`. -/
inductive JetKind
  | tau
  | reg (γ : ℝ)
  | beta

/-- The envelope `w_a`: `w_{γ_j}` for `θ_j`, `1` for `τ` and `β`. -/
def JetKind.env : JetKind → E → ℝ
  | .tau, _ => 1
  | .reg γ, ω => w γ ω
  | .beta, _ => 1

/-- The centring of the scores: `log(1+|ω|²)` for `β` (`|∂_β log f + log(1+|ω|²)| ≤ C`), `0` otherwise. -/
def JetKind.ctr : JetKind → E → ℝ
  | .beta, ω => Real.log (1 + ‖ω‖ ^ 2)
  | _, _ => 0

/-- The layout of the jet coordinates: orders `γ_j ∈ [0,d/2]`; the smoothness function `sm` is the `β` coordinate when
there is one, and constant when the smoothness is known. -/
structure JetLayout (d : ℕ) {ι : Type*} (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) : Prop where
  ord : ∀ a γ, kind a = .reg γ → 0 ≤ γ ∧ γ ≤ d / 2
  sm_beta : ∀ a, kind a = .beta → ∀ θ, sm θ = θ a
  sm_known : (∀ a, kind a ≠ .beta) → ∀ θ θ', sm θ = sm θ'

section Ops
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- `∂/∂ϑ_a`. -/
def Dj (a : ι) (F : (ι → ℝ) → N → ℝ) : (ι → ℝ) → N → ℝ :=
  fun θ η => lineDeriv ℝ (fun θ' => F θ' η) θ (Pi.single a 1)

/-- The derivative in the nuisance direction `v`. -/
def Dn (v : N) (F : (ι → ℝ) → N → ℝ) : (ι → ℝ) → N → ℝ := fun θ η => lineDeriv ℝ (F θ) η v

/-- `(ϑ,η) ↦ f_{ϑ,η}(ω)`. -/
def val (f : (ι → ℝ) → N → E → ℝ) (ω : E) : (ι → ℝ) → N → ℝ := fun θ η => f θ η ω

/-- `(ϑ,η) ↦ log f_{ϑ,η}(ω)`. -/
def lg (f : (ι → ℝ) → N → E → ℝ) (ω : E) : (ι → ℝ) → N → ℝ := fun θ η => Real.log (f θ η ω)

/-- `F` is differentiable with `|∇F| ≤ B`. -/
def GradLe (F B : E → ℝ) : Prop := ∀ ω, DifferentiableAt ℝ F ω ∧ ‖fderiv ℝ F ω‖ ≤ B ω

/-- The spectral densities are even and continuous. -/
structure EvenCont (f : (ι → ℝ) → N → E → ℝ) (V : Set (ι → ℝ)) (K : Set N) : Prop where
  even : ∀ θ ∈ V, ∀ η ∈ K, ∀ ω, f θ η (-ω) = f θ η ω
  cont : ∀ θ ∈ V, ∀ η ∈ K, Continuous (f θ η)

/-- `c(1+|ω|)^{-2β} ≤ f_{ϑ,η}(ω) ≤ C(1+|ω|)^{-2β}`, `β = sm ϑ`, on `V × K`. -/
def TwoSided (sm : (ι → ℝ) → ℝ) (f : (ι → ℝ) → N → E → ℝ) (V : Set (ι → ℝ)) (K : Set N) (c C : ℝ) : Prop :=
  ∀ θ ∈ V, ∀ η ∈ K, ∀ ω : E, c * w (2 * sm θ) ω ≤ f θ η ω ∧ f θ η ω ≤ C * w (2 * sm θ) ω

/-- `ass:scorebounds`, the bounds on `U × H'`: `log f` is `C²` in the parameters, with the bounds on the first and
second derivatives. -/
structure ScoreBounds (kind : ι → JetKind) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (U : Set (ι → ℝ)) (H' : Set N)
    (C : ℝ) : Prop where
  pos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω
  c2 : ∀ ω, ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H')
  jet : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω a, |Dj a (lg f ω) θ η + (kind a).ctr ω| ≤ C * (kind a).env ω
  nuis : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω v, |Dn v (lg f ω) θ η| ≤ C * w γ' ω * ‖v‖
  jetjet : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω a b,
    |Dj b (Dj a (lg f ω)) θ η| ≤ C * ((kind a).env ω * (kind b).env ω)
  nuisjet : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω a v, |Dn v (Dj a (lg f ω)) θ η| ≤ C * (w γ' ω * (kind a).env ω) * ‖v‖
  nuisnuis : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω v v', |Dn v' (Dn v (lg f ω)) θ η| ≤ C * w γ' ω * (‖v‖ * ‖v'‖)

/-- `ass:scorebounds`, last part, on `V × K` (`V = {ϑ₀}`, `K = H` in the assumption): `log f` and its first
derivatives are differentiable in `ω`, with gradients smaller by the factor `w₁`. -/
structure ScoreGrad (kind : ι → JetKind) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (V : Set (ι → ℝ)) (K : Set N)
    (C : ℝ) : Prop where
  log : ∀ θ ∈ V, ∀ η ∈ K, GradLe (fun ω => lg f ω θ η) (fun ω => C * w 1 ω)
  jet : ∀ θ ∈ V, ∀ η ∈ K, ∀ a, GradLe (fun ω => Dj a (lg f ω) θ η + (kind a).ctr ω)
    (fun ω => C * ((kind a).env ω * w 1 ω))
  nuis : ∀ θ ∈ V, ∀ η ∈ K, ∀ v, GradLe (fun ω => Dn v (lg f ω) θ η) (fun ω => C * (w γ' ω * w 1 ω) * ‖v‖)

/-- The same for the second derivatives (stated apart, so that the lemma covers both readings of "these functions"
in `ass:scorebounds`). -/
structure ScoreGrad2 (kind : ι → JetKind) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (V : Set (ι → ℝ)) (K : Set N)
    (C : ℝ) : Prop where
  jetjet : ∀ θ ∈ V, ∀ η ∈ K, ∀ a b, GradLe (fun ω => Dj b (Dj a (lg f ω)) θ η)
    (fun ω => C * ((kind a).env ω * (kind b).env ω * w 1 ω))
  nuisjet : ∀ θ ∈ V, ∀ η ∈ K, ∀ a v, GradLe (fun ω => Dn v (Dj a (lg f ω)) θ η)
    (fun ω => C * (w γ' ω * (kind a).env ω * w 1 ω) * ‖v‖)
  nuisnuis : ∀ θ ∈ V, ∀ η ∈ K, ∀ v v', GradLe (fun ω => Dn v' (Dn v (lg f ω)) θ η)
    (fun ω => C * (w γ' ω * w 1 ω) * (‖v‖ * ‖v'‖))

/-- **`ass:ellip` and `ass:scorebounds`** at the truth `ϑ₀`, with nuisance set `H ⊆ H'`: `U` a convex open neighbourhood
of `ϑ₀`, `H'` open convex; the score bounds on `U × H'`; the `ω`-gradients at `ϑ₀` and every `η ∈ H`; power-law decay at
`ϑ₀` and every `η ∈ H`, with constants not depending on `η`. -/
structure AssEllipScore (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (θ₀ : ι → ℝ)
    (U : Set (ι → ℝ)) (H H' : Set N) (c C : ℝ) : Prop where
  layout : JetLayout d kind sm
  γ'_gt : (d : ℝ) / 2 < γ'
  β₀_gt : (d : ℝ) / 2 < sm θ₀
  U_open : IsOpen U
  U_convex : Convex ℝ U
  mem : θ₀ ∈ U
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  sub : H ⊆ H'
  evenCont : EvenCont f U H'
  ellip : TwoSided sm f {θ₀} H c C
  bounds : ScoreBounds kind γ' f U H' C
  grad : ScoreGrad kind γ' f {θ₀} H C

/-- **`ass:ellip` and `ass:scorebounds` uniformly on the open convex set `Θ' × H'`** (the form used in `ass:ident`). -/
structure AssEllipScoreUnif (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ)
    (Θ' : Set (ι → ℝ)) (H' : Set N) (c C : ℝ) : Prop where
  layout : JetLayout d kind sm
  γ'_gt : (d : ℝ) / 2 < γ'
  β_gt : ∀ θ ∈ Θ', (d : ℝ) / 2 < sm θ
  Θ'_open : IsOpen Θ'
  Θ'_convex : Convex ℝ Θ'
  H'_open : IsOpen H'
  H'_convex : Convex ℝ H'
  evenCont : EvenCont f Θ' H'
  ellip : TwoSided sm f Θ' H' c C
  bounds : ScoreBounds kind γ' f Θ' H' C
  grad : ScoreGrad kind γ' f Θ' H' C

/-! ### The grid assumptions -/

/-- `ass:A` for `ϑ ↦ f_{ϑ,η}`, every `η ∈ K`, with constants not depending on `η`. -/
structure AssA (sm : (ι → ℝ) → ℝ) (f : (ι → ℝ) → N → E → ℝ) (Θ' : Set (ι → ℝ)) (K : Set N) (c C : ℝ) : Prop where
  β_gt : ∀ θ ∈ Θ', (d : ℝ) < 2 * sm θ
  evenCont : EvenCont f Θ' K
  ellip : TwoSided sm f Θ' K c C

/-- `ass:B` for `ϑ ↦ f_{ϑ,η}`, every `η ∈ K`, with constants not depending on `η` ((B1), (B2)). -/
structure AssB (kind : ι → JetKind) (f : (ι → ℝ) → N → E → ℝ) (Θ' : Set (ι → ℝ)) (K : Set N) (C : ℝ) : Prop where
  c2 : ∀ η ∈ K, ∀ ω, ContDiffOn ℝ 2 (fun θ => f θ η ω) Θ'
  b1 : ∀ θ ∈ Θ', ∀ η ∈ K, ∀ ω a, |Dj a (val f ω) θ η| ≤ C * (kind a).env ω * f θ η ω
  b1' : ∀ θ ∈ Θ', ∀ η ∈ K, ∀ ω a b,
    |Dj b (Dj a (val f ω)) θ η| ≤ C * ((kind a).env ω * (kind b).env ω) * f θ η ω
  b2c : ∀ θ ∈ Θ', ∀ η ∈ K, ContDiff ℝ 1 (f θ η)
  b2 : ∀ θ ∈ Θ', ∀ η ∈ K, ∀ ω, ‖fderiv ℝ (f θ η) ω‖ ≤ C * w 1 ω * f θ η ω
  b2c' : ∀ θ ∈ Θ', ∀ η ∈ K, ∀ a, ContDiff ℝ 1 (fun ω => Dj a (val f ω) θ η)
  b2' : ∀ θ ∈ Θ', ∀ η ∈ K, ∀ a ω,
    ‖fderiv ℝ (fun ω => Dj a (val f ω) θ η) ω‖ ≤ C * ((kind a).env ω * w 1 ω) * f θ η ω

/-- `ass:E` for `ϑ ↦ f_{ϑ,η}`, every `η ∈ K`, with constants not depending on `η`. -/
structure AssE (sm : (ι → ℝ) → ℝ) (f : (ι → ℝ) → N → E → ℝ) (θ₀ : ι → ℝ) (U : Set (ι → ℝ)) (K : Set N)
    (c C : ℝ) : Prop where
  β₀_gt : (d : ℝ) / 2 < sm θ₀
  evenCont : EvenCont f U K
  ellip : TwoSided sm f {θ₀} K c C

/-- `ass:F` for `ϑ ↦ f_{ϑ,η}`, every `η ∈ K`, with constants not depending on `η`: (i), (ii) on `U`, (iii) at the points
of `V` (`V = {ϑ₀}` in `ass:F`, `V = Θ'` in `ass:K`(i) and `ass:nlbeta`(i)). -/
structure AssF (kind : ι → JetKind) (f : (ι → ℝ) → N → E → ℝ) (U V : Set (ι → ℝ)) (K : Set N) (C : ℝ) : Prop where
  pos : ∀ θ ∈ U, ∀ η ∈ K, ∀ ω, 0 < f θ η ω
  c2 : ∀ η ∈ K, ∀ ω, ContDiffOn ℝ 2 (fun θ => Real.log (f θ η ω)) U
  i : ∀ θ ∈ U, ∀ η ∈ K, ∀ ω a, |Dj a (lg f ω) θ η + (kind a).ctr ω| ≤ C * (kind a).env ω
  ii : ∀ θ ∈ U, ∀ η ∈ K, ∀ ω a b, |Dj b (Dj a (lg f ω)) θ η| ≤ C * ((kind a).env ω * (kind b).env ω)
  iii_c1 : ∀ θ ∈ V, ∀ η ∈ K, ContDiff ℝ 1 (fun ω => lg f ω θ η)
  iii_c1' : ∀ θ ∈ V, ∀ η ∈ K, ∀ a, ContDiff ℝ 1 (fun ω => Dj a (lg f ω) θ η)
  iii : ∀ θ ∈ V, ∀ η ∈ K, GradLe (fun ω => lg f ω θ η) (fun ω => C * w 1 ω)
  iii' : ∀ θ ∈ V, ∀ η ∈ K, ∀ a, GradLe (fun ω => Dj a (lg f ω) θ η + (kind a).ctr ω)
    (fun ω => C * ((kind a).env ω * w 1 ω))

/-- `ass:H`(i) on `U × H'`. -/
structure AssHi (kind : ι → JetKind) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (U : Set (ι → ℝ)) (H' : Set N)
    (C : ℝ) : Prop where
  γ'_gt : (d : ℝ) / 2 < γ'
  pos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω
  c2 : ∀ ω, ContDiffOn ℝ 2 (fun p : (ι → ℝ) × N => Real.log (f p.1 p.2 ω)) (U ×ˢ H')
  nuis : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω v, |Dn v (lg f ω) θ η| ≤ C * w γ' ω * ‖v‖
  nuisjet : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω a v, |Dn v (Dj a (lg f ω)) θ η| ≤ C * (w γ' ω * (kind a).env ω) * ‖v‖

/-- The bounds of `ass:J`: (i) power-law decay on `Θ' × H'`; (ii) `ass:H`(i) on `Θ' × H'`, `ass:A`, `ass:B` on `Θ'` for
every `η ∈ H` (`ass:H`(ii)), and `|∂_η² log f| ≤ Cw_{γ'}` on `Θ' × H'`. -/
structure AssJ12 (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (Θ' : Set (ι → ℝ))
    (H H' : Set N) (c C : ℝ) : Prop where
  ji : TwoSided sm f Θ' H' c C
  hi : AssHi kind γ' f Θ' H' C
  hiiA : AssA sm f Θ' H c C
  hiiB : AssB kind f Θ' H C
  nuisnuis : ∀ θ ∈ Θ', ∀ η ∈ H', ∀ ω v v', |Dn v' (Dn v (lg f ω)) θ η| ≤ C * w γ' ω * (‖v‖ * ‖v'‖)

/-- `ass:K`(i) for `ϑ ↦ f_{ϑ,η}`, every `η ∈ K`, with constants not depending on `η`. -/
structure AssKi (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) (f : (ι → ℝ) → N → E → ℝ) (Θ' : Set (ι → ℝ)) (K : Set N)
    (βlo βhi c C : ℝ) : Prop where
  βlo_gt : (d : ℝ) / 2 < βlo
  range : ∀ θ ∈ Θ', sm θ ∈ Icc βlo βhi
  evenCont : EvenCont f Θ' K
  ellip : TwoSided sm f Θ' K c C
  F : AssF kind f Θ' Θ' K C

/-- `ass:nlbeta`(i): power-law decay on `Θ' × H'`; `ass:F` on `Θ'` for every `η ∈ H'`, part (iii) at every point; the
nuisance bounds of `ass:scorebounds` on `Θ' × H'`, with the `ω`-gradients at `ϑ₀` and `η ∈ H`; and
`|∇_ω log f_{ϑ,η}| ≤ C(1+|ω|)^{-1}` on `Θ' × H'`. -/
structure AssNlBetai (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) (γ' : ℝ) (f : (ι → ℝ) → N → E → ℝ) (θ₀ : ι → ℝ)
    (Θ' : Set (ι → ℝ)) (H H' : Set N) (βlo βhi c C : ℝ) : Prop where
  βlo_gt : (d : ℝ) / 2 < βlo
  range : ∀ θ ∈ Θ', sm θ ∈ Icc βlo βhi
  evenCont : EvenCont f Θ' H'
  ellip : TwoSided sm f Θ' H' c C
  F : AssF kind f Θ' Θ' H' C
  nuis : ScoreBounds kind γ' f Θ' H' C
  nuisGrad : ScoreGrad kind γ' f {θ₀} H C
  gradLog : ∀ θ ∈ Θ', ∀ η ∈ H', GradLe (fun ω => lg f ω θ η) (fun ω => C * (1 + ‖ω‖)⁻¹)

/-! ### The augmented family -/

/-- The deviation `h_⋆` of the truth from the working family (`sec:semipar`, Setting): `|h_⋆| ≤ C w_{γ'}`,
`|∇_ω h_⋆| ≤ C w_{γ'} w₁`, `1 + h_⋆ ≥ c > 0`; `h_⋆` is even, as `f_⋆` is a spectral density. -/
structure Deviation (γ' : ℝ) (h : E → ℝ) (ch Ch : ℝ) : Prop where
  ch_pos : 0 < ch
  Ch_pos : 0 < Ch
  even : ∀ ω, h (-ω) = h ω
  abs_h_le : ∀ ω, |h ω| ≤ Ch * w γ' ω
  grad : GradLe h (fun ω => Ch * (w γ' ω * w 1 ω))
  lower : ∀ ω, ch ≤ 1 + h ω

/-- **The augmented family** `f_{ϑ,(η,t)} = f_{ϑ,η}(1 + t h_⋆)`, nuisance `(η,t) ∈ N × ℝ`. -/
def aug (f : (ι → ℝ) → N → E → ℝ) (h : E → ℝ) : (ι → ℝ) → N × ℝ → E → ℝ :=
  fun θ e ω => f θ e.1 ω * (1 + e.2 * h ω)

end Ops

end MLEJets.SemiAug56c
