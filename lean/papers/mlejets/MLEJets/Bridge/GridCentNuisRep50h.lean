import MLEJets.Bridge.GridInfoEquicontRep50h
import MLEJets.Bridge.P3L2RepFoldN
import MLEJets.Bridge.GridCentNuisJoint50e

/-!
# Towards the `η`-dependent `L²` links of the centred nuisance model (unknown smoothness)

* `L2Rep.ept_of_rebase` (general): (E) transfers along a rescaling of the symbol `1 + r' = (1 + r)κ` with a
  `u`-independent factor `κ ≥ 0` (`Dr' = κDr`, `D2r' = κD2r`, envelopes `M' ≥ κM`, `M'ₐM'ᵦ ≥ κMₐMᵦ`).
* `P3FoldCov.infoEquicontOn_l2Rep` (general): for any folded covariance data and the concrete `L²(C_h)`
  representation `C.l2Rep` (base `(0,η₀)`, symbol `r_{u,η} = F(u,η)/F(0,η₀) - 1`, any derivative/envelope fields),
  `InfoEquicontOn H` from (E), (F4), (N), `Reg` and range bounds of that representation (`infoEquicontOn_of_repN`).
* `centNuisRep`: the `L²(C_h)` representation of the centred grid model with nuisance `centNuisCov`, based at
  `(0,η₀)`, with a nuisance-dependent symbol `r_{u,η}`; `centNuisRep_whitens` (whitening at every `(u,η)`),
  `centNuisRep_η₀`, `centNuisRep_r`, **`centNuisRep_r_rebase`**: `1 + r_{u,η} = (1 + rᵉ_{u,η})κ_η` with `rᵉ` the
  symbol of the slice `centSlice η` at its own base `(0,η)` and `κ_η = F(0,η)/F(0,η₀) > 0` — the identity through
  which the slice-wise (fixed-nuisance) `L²` facts transfer to the joint representation.

The `L²` links `hM/hA/hR/hS` of `centNuis_jointbeta_{reml,prof}_reduce` themselves (with this representation) are
NOT derived here.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m m' : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X]

/-- **(E) along a rescaled symbol**: `1 + r'_{v,η} = (1 + r_{v,η})κ` (`κ ≥ 0`, independent of `v`), `Dr' = κDr`,
`D2r' = κD2r`, `M' ≥ κM`, `M'ₐM'ᵦ ≥ κMₐMᵦ`: (E) for `R` at `(u,η)` gives (E) for `R'` at `(u,η)`. -/
lemma ept_of_rebase {R : L2Rep q N m X} {R' : L2Rep q N m' X} {n : ℕ} {u : Fin q → ℝ} {η : N} (κ : X → ℝ)
    (hκ : ∀ x, 0 ≤ κ x)
    (hr : ∀ v x, R'.r n v η x = (1 + R.r n v η x) * κ x - 1)
    (hDr : ∀ v x, R'.Dr n v η x = κ x • R.Dr n v η x)
    (hD2 : ∀ a v x, R'.D2r n a v η x = κ x • R.D2r n a v η x)
    (hM : ∀ a x, κ x * R.M n a x ≤ R'.M n a x)
    (hM2 : ∀ a b x, κ x * (R.M n a x * R.M n b x) ≤ R'.M n a x * R'.M n b x)
    (hE : R.Ept n u η) : R'.Ept n u η := by
  intro x
  obtain ⟨h1, h2, h3, h4⟩ := hE x
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · have e : (fun v => R'.r n v η x) = fun v => κ x * R.r n v η x + (κ x - 1) := funext fun v => by
      rw [hr]; ring
    rw [e, hDr]
    exact (h1.const_mul (κ x)).add_const _
  · have e : (fun v => R'.Dr n v η x (Pi.single a 1)) = fun v => κ x * R.Dr n v η x (Pi.single a 1) :=
      funext fun v => by rw [hDr]; rfl
    rw [e, hD2]
    exact (h2 a).const_mul (κ x)
  · rw [hDr]
    change |κ x * R.Dr n u η x (Pi.single a 1)| ≤ _
    rw [abs_mul, abs_of_nonneg (hκ x)]
    exact (mul_le_mul_of_nonneg_left (h3 a) (hκ x)).trans (hM a x)
  · rw [hD2]
    change |κ x * R.D2r n a u η x (Pi.single b 1)| ≤ _
    rw [abs_mul, abs_of_nonneg (hκ x)]
    exact (mul_le_mul_of_nonneg_left (h4 a b) (hκ x)).trans (hM2 a b x)

end L2Rep

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldCov

/-- **`InfoEquicontOn` for folded covariance data through its concrete `L²(C_h)` representation** (base `(0,η₀)`,
nuisance-dependent symbol `r_{u,η} = F(u,η)/F(0,η₀) - 1`). -/
theorem infoEquicontOn_l2Rep (C : P3FoldCov q r d) (A : P3Atoms q r C.N)
    {W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ}
    {hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω} {hmeas : ∀ n, Measurable (C.F n 0 C.η0)}
    {hW : ∀ n, IsUnit (W n).det} {hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0}
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Me : ℕ → Fin q → E × Fin 2 → ℝ} {ρ : ℕ → E × Fin 2 → ℝ}
    {H : Set (P3Vec r)} (hH : Convex ℝ H)
    (hrm : ∀ n v η, AEStronglyMeasurable ((C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).r n v η)
      ((C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).ν n))
    (hbdd : ∃ B, ∀ n u η x, |(C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).r n u η x| ≤ B)
    (hrange : ∃ c > 0, ∀ n u η x, c ≤ 1 + (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).r n u η x)
    (hR : (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).Reg) (hF4 : (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).HF4)
    (hE : ∀ T : ℝ, (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).HE (fun _ => Metric.closedBall 0 T) H)
    {w : ℝ → ℝ} (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (hN1 : ∀ T : ℝ, (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).HN1on w (fun _ => Metric.closedBall 0 T) H)
    {Lη : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → P3Vec r →L[ℝ] ℝ}
    (hmix : ∀ T : ℝ, (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).HNmixOn w (fun _ => Metric.closedBall 0 T) H Lη) :
    (C.toCovData.toModel A).InfoEquicontOn H :=
  infoEquicontOn_of_repN (C.toCovData.isCovModel_toModel A).infoMatches (V := W) l2Rep_whitens hH hrm hbdd
    hrange hR hF4 hE hw0 hw1 hN1 hmix

end P3FoldCov

section centNuis

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

lemma centNuisCov_F_zero (n : ℕ) (ω : E) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 η0 ω =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 ω := by
  unfold centNuisCov; rfl

lemma centNuisCov_Sig_zero (n : ℕ) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n 0 η0 =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.Sig n 0
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 :=
  centNuisCov_Sig hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η0

/-- **The `L²(C_h)` representation of the centred grid model with nuisance**, based at `(0,η₀)` (factor of the
slice at `η₀`), with the nuisance-dependent symbol `r_{u,η} = F(u,η)/F(0,η₀) - 1`; derivative fields, envelopes and
radius are parameters. -/
noncomputable def centNuisRep
    (Dr : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) :
    L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).l2Rep
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW
    (fun n ω => (centNuisCov_F_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ω).symm ▸
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n ω)
    (fun n => by
      have e : (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 η0 =
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
            (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 :=
        funext (centNuisCov_F_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n)
      exact e ▸ (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_meas n)
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW_unit
    (fun n => (centNuisCov_Sig_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n).symm ▸
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW_mul n) Dr D2r Me ρ

/-- Whitening at every `(u,η)`: `W⁻¹Σₙ(u,η)W⁻ᵀ = I + Eₙ(u,η)`. -/
theorem centNuisRep_whitens {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).WhitensCov
      (fun n u η => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) η)
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW :=
  P3FoldCov.l2Rep_whitens

lemma centNuisRep_η₀ {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} : (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).η₀ = η0 := rfl

/-- The symbol: `r_{u,η} = F(u,η)/F(0,η₀) - 1`. -/
lemma centNuisRep_r {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x =
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1 - 1 := rfl

/-- `κ_η = F(0,η)/F(0,η₀)`, the ratio of the base densities of the slices at `η` and at `η₀`. -/
noncomputable def centNuisKappa (n : ℕ) (η : P3Vec r) (x : E × Fin 2) : ℝ :=
  (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η x.1 /
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1

lemma centNuisKappa_pos (n : ℕ) (η : P3Vec r) (x : E × Fin 2) :
    0 < centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x :=
  div_pos ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).F_zero_pos n x.1)
    ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n x.1)

/-- **Rebasing identity**: `1 + r_{u,η} = (1 + rᵉ_{u,η})κ_η`, `rᵉ` the symbol of the slice `centSlice η` at its own
base `(0,η)` (any derivative fields `DrS`, `D2rS`, envelopes `MS`, radius `ρS` of the slice representation). -/
theorem centNuisRep_r_rebase {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (η : P3Vec r)
    {DrS : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rS : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MS : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρS : ℕ → E × Fin 2 → ℝ}
    (n : ℕ) (u : Fin (p + 2) → ℝ) (x : E × Fin 2) :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x =
      (1 + ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).l2Rep DrS D2rS MS ρS).r n u η x) *
        centNuisKappa hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n η x - 1 := by
  have h1 := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).F_zero_pos n x.1
  have h2 := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n x.1
  rw [centNuisRep_r]
  show _ = (1 + ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η x.1 - 1)) *
      ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η x.1 /
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1) - 1
  simp only [centSlice_η0] at h1 h2
  rw [add_sub_cancel]
  congr 1
  rw [div_mul_div_cancel₀ h1.ne']

/-- At `η₀` the joint representation has the symbol of the slice at `η₀` (`κ_{η₀} = 1`). -/
theorem centNuisRep_r_eta0 {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ}
    {DrS : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rS : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MS : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρS : ℕ → E × Fin 2 → ℝ}
    (n : ℕ) (u : Fin (p + 2) → ℝ) (x : E × Fin 2) :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x =
      ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).l2Rep DrS D2rS MS ρS).r n u η0 x := rfl

end centNuis

end MLEJets.Bridge
