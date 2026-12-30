import MLEJets.Bridge.GridCentNuisKappa50h
import MLEJets.Bridge.GridCentNuisLocalise_51h
import MLEJets.Bridge.P3CentModelURatio

/-!
# G1' groundwork: the `L²(C_h)` representation of the UNCLIPPED centred grid model with nuisance

Re-run on `centNuisCovU` (slices `centSliceU = centModelU`, parameter set `A_h⁻¹U`, K(i) at every `η ∈ H`) of the
representation layer of the 50h chain (`GridCentNuisRep50h`, `GridCentNuisKappa50h`), names suffixed `U`:

* `centNuisRepU` (base `(0,η₀)`, symbol `r_{u,η} = F(u,η)/F(0,η₀) - 1`), `centNuisRepU_whitens`, `centNuisRep_rU`;
* `centNuisKappaU`, `centNuisKappa_boundsU`, `centNuisRep_r_rebaseU`, `centNuisRep_r_eta0U`;
* `centSlice_FU`, `centNuisCov_F_ratioU` (`e^{-K}F(u,η₀) ≤ F(u,η) ≤ e^KF(u,η₀)`, every `u`), `centNuisRep_range_ofU`,
  `centNuisRep_r_measU`, `centNuis_hypF1U`;
* **`centNuisRep_range_nearU`**: (F1) range of the unclipped representation on the near set
  `{|Δ_ββu_β| < ε₀/2, |Δ_ββu_β|log(1/h) ≤ K₀}` × `H` (no distance clipping).

These are the first layer of the re-run of the 50h–51d near-set chain on `A_h⁻¹U` (G1').

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section centNuisU

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The unclipped slice's base nuisance is `e`. -/
lemma centSliceU_η0 (e : P3Vec r) :
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.η0 = e := rfl

lemma centNuisCov_F_zeroU (n : ℕ) (ω : E) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 η0 ω =
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 ω := by
  unfold centNuisCovU; rfl

lemma centNuisCov_Sig_zeroU (n : ℕ) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n 0 η0 =
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.Sig n 0
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 := by
  unfold P3FoldCov.Sig
  rw [show (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 η0 =
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 from
    funext (centNuisCov_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n)]
  rfl

/-- **The `L²(C_h)` representation of the centred grid model with nuisance**, based at `(0,η₀)` (factor of the
slice at `η₀`), with the nuisance-dependent symbol `r_{u,η} = F(u,η)/F(0,η₀) - 1`; derivative fields, envelopes and
radius are parameters. -/
noncomputable def centNuisRepU
    (Dr : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) :
    L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).l2Rep
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW
    (fun n ω => (centNuisCov_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n ω).symm ▸
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n ω)
    (fun n => by
      have e : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 η0 =
          (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
            (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 :=
        funext (centNuisCov_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n)
      exact e ▸ (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_meas n)
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW_unit
    (fun n => (centNuisCov_Sig_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n).symm ▸
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW_mul n) Dr D2r Me ρ

/-- Whitening at every `(u,η)`: `W⁻¹Σₙ(u,η)W⁻ᵀ = I + Eₙ(u,η)`. -/
theorem centNuisRep_whitensU {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).WhitensCov
      (fun n u η => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) η)
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW :=
  P3FoldCov.l2Rep_whitens

lemma centNuisRep_η₀U {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} : (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).η₀ = η0 := rfl

/-- The symbol: `r_{u,η} = F(u,η)/F(0,η₀) - 1`. -/
lemma centNuisRep_rU {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x =
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1 - 1 := rfl

/-- `κ_η = F(0,η)/F(0,η₀)`, the ratio of the base densities of the slices at `η` and at `η₀`. -/
noncomputable def centNuisKappaU (n : ℕ) (η : P3Vec r) (x : E × Fin 2) : ℝ :=
  (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η x.1 /
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1

lemma centNuisKappa_posU (n : ℕ) (η : P3Vec r) (x : E × Fin 2) :
    0 < centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x :=
  div_pos ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).F_zero_pos n x.1)
    ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n x.1)

/-- **Rebasing identity**: `1 + r_{u,η} = (1 + rᵉ_{u,η})κ_η`, `rᵉ` the symbol of the slice `centSlice η` at its own
base `(0,η)` (any derivative fields `DrS`, `D2rS`, envelopes `MS`, radius `ρS` of the slice representation). -/
theorem centNuisRep_r_rebaseU {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (η : P3Vec r)
    {DrS : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rS : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MS : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρS : ℕ → E × Fin 2 → ℝ}
    (n : ℕ) (u : Fin (p + 2) → ℝ) (x : E × Fin 2) :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x =
      (1 + ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).l2Rep DrS D2rS MS ρS).r n u η x) *
        centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x - 1 := by
  have h1 := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).F_zero_pos n x.1
  have h2 := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n x.1
  rw [centNuisRep_rU]
  show _ = (1 + ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η x.1 - 1)) *
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η x.1 /
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1) - 1
  simp only [centSliceU_η0] at h1 h2
  rw [add_sub_cancel]
  congr 1
  rw [div_mul_div_cancel₀ h1.ne']

/-- At `η₀` the joint representation has the symbol of the slice at `η₀` (`κ_{η₀} = 1`). -/
theorem centNuisRep_r_eta0U {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ}
    {DrS : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rS : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MS : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρS : ℕ → E × Fin 2 → ℝ}
    (n : ℕ) (u : Fin (p + 2) → ℝ) (x : E × Fin 2) :
    (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x =
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).l2Rep DrS D2rS MS ρS).r n u η0 x := rfl


/-- The base density of the slice at `η ∈ H`: `F(0,η) = (e^{L_η(x₀,·)})_h`. -/
lemma centSlice_F_zeroU {η : P3Vec r} (hη : η ∈ H) (n : ℕ) :
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n 0 η =
      foldE (h n) (fun ω => Real.exp (L η x₀ ω)) := by
  have e := P3FoldModelN.toFoldCov_F_zero (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η) n η
  rw [e]
  have e2 : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ n
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ϑ0 =
      fun ω => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) (ofJet x₀)) ω) := rfl
  have e3 : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).h n = h n := rfl
  rw [e2, e3, cent_ofJet, cnH_of_mem hη]

/-- **`κ_η` is bounded above and below, uniformly in `n`, `η ∈ H` and `x`.** -/
theorem centNuisKappa_boundsU : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ η ∈ H, ∀ x : E × Fin 2,
    Real.exp (-K) ≤ centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x ∧
      centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x ≤ Real.exp K := by
  obtain ⟨R, hR⟩ := hH.H_compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hH.η0_mem)
  refine ⟨CN * (R + ‖η0‖), mul_nonneg hH.CN_nonneg (by positivity), fun n η hη x => ?_⟩
  set K := CN * (R + ‖η0‖)
  have hD : ‖η - η0‖ ≤ R + ‖η0‖ := (norm_sub_le _ _).trans (add_le_add (hR η hη) le_rfl)
  have hLd : ∀ ω, |L η x₀ ω - L η0 x₀ ω| ≤ K := fun ω =>
    (hH.abs_L_sub_le hx₀ (hH.H_sub hη) (hH.H_sub hH.η0_mem) ω).trans
      (mul_le_mul_of_nonneg_left hD hH.CN_nonneg)
  have hpt : ∀ ω, Real.exp (-K) * Real.exp (L η0 x₀ ω) ≤ Real.exp (L η x₀ ω) ∧
      Real.exp (L η x₀ ω) ≤ Real.exp K * Real.exp (L η0 x₀ ω) := fun ω => by
    rw [← Real.exp_add, ← Real.exp_add]
    have := abs_le.1 (hLd ω)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  -- summability of the folds of `e^{L_{η₀}(x₀,·)}`
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hfs : ∀ ω, Summable fun q : Fin d → ℤ =>
      Real.exp (L η0 x₀ (ω + (2 * π / h n) • intVec q)) := fun ω => by
    have hi : ∀ v, S0.fθ n S0.ϑ0 v ≤ S0.B n * (1 + ‖v‖) ^ (-S0.s n) := S0.hi n _ (S0.mem0 n)
    have e2 : S0.fθ n S0.ϑ0 = fun ω => Real.exp (L η0 x₀ ω) := by
      show (fun ω => Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) (ofJet x₀)) ω)) = _
      rw [cent_ofJet, cnH_of_mem hH.η0_mem]
    rw [e2] at hi
    exact summable_fold_of_le (hh n) (S0.s_gt n) (fun v => (Real.exp_pos _).le) hi ω
  have hb := foldSum_ratio_bounds (h := h n) (Real.exp_pos (-K)).le (fun v => (Real.exp_pos _).le) hfs hpt
    (WithLp.ofLp x.1)
  have hpos0 : 0 < foldSum (h n) (fun ω => Real.exp (L η0 x₀ ω)) (WithLp.ofLp x.1) := by
    have := S0.F_zero_pos n x.1
    rw [centSliceU_η0, centSlice_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem] at this
    exact this
  unfold centNuisKappaU
  rw [centSlice_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη,
    centSlice_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem]
  unfold foldE
  exact ⟨(le_div_iff₀ hpos0).2 hb.1, (div_le_iff₀ hpos0).2 hb.2⟩


/-- The density of the slice at `η ∈ H`: `F(u,η) = (e^{L_η(y_u,·)})_h`, `y_u = A_h(ptS u)` (the clipped parameter,
common to all slices). -/
lemma centSlice_FU {η : P3Vec r} (hη : η ∈ H) (n : ℕ) (u : P3Vec (p + 2)) :
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η =
      foldE (h n) (fun ω => Real.exp (L η (cent x₀.2.2 (h n)
        ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n u)) ω)) := by
  have e : (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η =
      foldE (h n) (fun ω => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n)
        ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n u)) ω)) := rfl
  rw [e, cnH_of_mem hη]

/-- **Two-sided comparison of the slices**: `e^{-K}F(u,η₀) ≤ F(u,η) ≤ e^{K}F(u,η₀)` for `η ∈ H`, all `n`, `u`. -/
theorem centNuisCov_F_ratioU : ∃ K : ℝ, 0 ≤ K ∧ ∀ n (u : P3Vec (p + 2)), ∀ η ∈ H, ∀ ω : E,
    Real.exp (-K) * (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 ω ≤
        (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η ω ∧
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η ω ≤
        Real.exp K * (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 ω := by
  obtain ⟨K, hK0, hK⟩ := hH.exists_L_sub_le
  refine ⟨K, hK0, fun n u η hη ω => ?_⟩
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set y := cent x₀.2.2 (h n) (S0.ptS n u)
  have hyU : y ∈ U := S0.ptS_mem n u
  have e1 : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η =
      foldE (h n) (fun ω => Real.exp (L η y ω)) := centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη n u
  have e0 : (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 =
      foldE (h n) (fun ω => Real.exp (L η0 y ω)) :=
    centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem n u
  have hpt : ∀ ω, Real.exp (-K) * Real.exp (L η0 y ω) ≤ Real.exp (L η y ω) ∧
      Real.exp (L η y ω) ≤ Real.exp K * Real.exp (L η0 y ω) := fun ω => by
    rw [← Real.exp_add, ← Real.exp_add]
    have := abs_le.1 (hK η hη y hyU ω)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hfs : ∀ ω, Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / h n) • intVec q)) := fun ω => by
    have hi : ∀ v, S0.fθ n (S0.ptS n u) v ≤ S0.B n * (1 + ‖v‖) ^ (-S0.s n) := S0.hi n _ (S0.ptS_mem n u)
    have e2 : S0.fθ n (S0.ptS n u) = fun ω => Real.exp (L η0 y ω) := by
      show (fun ω => Real.exp (L (cnH H η0 η0) y ω)) = _
      rw [cnH_of_mem hH.η0_mem]
    rw [e2] at hi
    exact summable_fold_of_le (hh n) (S0.s_gt n) (fun v => (Real.exp_pos _).le) hi ω
  rw [e1, e0]
  unfold foldE
  exact foldSum_ratio_bounds (Real.exp_pos (-K)).le (fun v => (Real.exp_pos _).le) hfs hpt _

/-- **(F1) on `{all u} × H` for `centNuisRepU` from (F1) at `η₀`**: if `c ≤ 1 + r_{u,η₀} ≤ C` for all `n, u, x`, then
`e^{-K}c ≤ 1 + r_{u,η} ≤ e^{K}C` for all `η ∈ H` (on any set of `(n,u)` where the bound at `η₀` holds). -/
theorem centNuisRep_range_ofU
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} {c C : ℝ}
    {P : ℕ → (Fin (p + 2) → ℝ) → Prop}
    (h0 : ∀ n u, P n u → ∀ x, c ≤ 1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ∧
      1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n u, P n u → ∀ η ∈ H, ∀ x,
      Real.exp (-K) * c ≤ 1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ∧
      1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ≤ Real.exp K * C := by
  obtain ⟨K, hK0, hK⟩ := centNuisCov_F_ratioU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
  refine ⟨K, hK0, fun n u hPu η hη x => ?_⟩
  have hpos := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_pos n x.1
  rw [centSliceU_η0] at hpos
  have hr : ∀ e, 1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u e x =
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 u) e x.1 /
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0 η0 x.1 := fun e => by
    rw [centNuisRep_rU, add_sub_cancel]; rfl
  have h0' := h0 n u hPu x
  rw [hr] at h0' ⊢
  obtain ⟨hk1, hk2⟩ := hK n (WithLp.toLp 2 u) η hη x.1
  have hep := Real.exp_pos K
  have hem := Real.exp_pos (-K)
  constructor
  · rw [le_div_iff₀ hpos] at h0' ⊢
    nlinarith [h0'.1]
  · rw [div_le_iff₀ hpos] at h0' ⊢
    nlinarith [h0'.2]

/-- Measurability of the symbol of `centNuisRepU`. -/
lemma centNuisRep_r_measU
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (v : Fin (p + 2) → ℝ)
    (η : P3Vec r) :
    AEStronglyMeasurable ((centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n v η)
      ((centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).ν n) := by
  set Se := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have e : (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n v η = fun x : E × Fin 2 =>
      foldE (Se.h n) (Se.fθ n (Se.ptS n (WithLp.toLp 2 v))) x.1 /
        foldE (S0.h n) (S0.fθ n (S0.ptS n 0)) x.1 - 1 := rfl
  rw [e]
  have h1 : Measurable (foldE (d := d) (Se.h n) (Se.fθ n (Se.ptS n (WithLp.toLp 2 v)))) :=
    P3FoldModelN.foldE_meas (Se.fθ_meas n _ (Se.ptS_mem n _)) _
  have h2 : Measurable (foldE (d := d) (S0.h n) (S0.fθ n (S0.ptS n 0))) :=
    P3FoldModelN.foldE_meas (S0.fθ_meas n _ (S0.ptS_mem n _)) _
  exact (((h1.comp measurable_fst).div (h2.comp measurable_fst)).sub_const 1).aestronglyMeasurable

/-- **(F1) on `𝒮ₙ × H` for the centred model with nuisance and `L²`-spectral atoms**, from the range of the symbol
at `η₀` (`centNuisRep_range_ofU`): the model `D.toModel ((A.withL2Spec R).withL2Local R dl Sig)` of the covariance data
`D = centNuisCov` with `R = centNuisRepU` satisfies `HypF1 S H`. -/
theorem centNuis_hypF1U
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} (hN : ∀ n, 0 < N n) {c C : ℝ} (hc : 0 < c)
    {P : ℕ → (Fin (p + 2) → ℝ) → Prop}
    (h0 : ∀ n u, P n u → ∀ x, c ≤ 1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ∧
      1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η0 x ≤ C)
    (A : P3Atoms (p + 2) r N) (dl : ℕ) (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (S : ℕ → Set (P3Vec (p + 2))) (hS : ∀ᶠ n in atTop, ∀ u ∈ S n, P n u.ofLp) (hcC : c ≤ C) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ)).withL2Local
        (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ) dl Sig)).HypF1 S H := by
  set R := centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ
  obtain ⟨K, hK0, hK⟩ := centNuisRep_range_ofU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm h0
  have hcC' : Real.exp (-K) * c ≤ Real.exp K * C := by
    have : Real.exp (-K) ≤ Real.exp K := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-K) * c ≤ Real.exp K * c := mul_le_mul_of_nonneg_right this hc.le
      _ ≤ Real.exp K * C := mul_le_mul_of_nonneg_left hcC (Real.exp_pos K).le
  obtain ⟨hspec, hnorm⟩ := R.specOn_of_range (𝒰 := fun n => {u | P n u}) (H := H) hcC'
    (fun n u η => centNuisRep_r_measU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η)
    (Eventually.of_forall fun n u hu η hη x => hK n u hu η hη x)
  refine ⟨Real.exp (-K) * c, max (Real.exp K * C) (max (Real.exp K * C - 1) (1 - Real.exp (-K) * c)),
    mul_pos (Real.exp_pos _) hc, ?_⟩
  filter_upwards [hspec, hnorm, hS] with n hs hn hSn u hu η hη
  have : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  have hs' := hs u.ofLp (hSn u hu) η hη
  exact ⟨le_ciInf fun i => (hs' i).1, ciSup_le fun i => (hs' i).2.trans (le_max_left _ _),
    (hn u.ofLp (hSn u hu) η hη).trans (le_max_right _ _)⟩

/-- **(F1) for the unclipped centred nuisance representation on the near region** `|Δ_ββu_β| < ε₀/2`,
`|Δ_ββu_β|log(1/h) ≤ K₀`, all `η ∈ H` (K(i) at `η₀` through `centModelU_l2Rep_range_K`, Assumption H(i) through
`centNuisCov_F_ratioU`). -/
theorem centNuisRep_range_nearU (Knear : ℝ) (hKnear : 0 ≤ Knear)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} :
    ∃ c C K : ℝ, 0 < c ∧ c ≤ C ∧ 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear → ∀ η ∈ H, ∀ x,
      Real.exp (-K) * c ≤ 1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ∧
      1 + (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).r n u η x ≤ Real.exp K * C := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨c, C, hc, hcC, hr⟩ := centModelU_l2Rep_range_K (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he)
    (hKη _ he) N η0 Δ noise h m hΔ hh hh1 hm Knear hKnear
  obtain ⟨K, hK0, hK⟩ := centNuisRep_range_ofU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (DrJ := DrJ) (D2rJ := D2rJ)
    (MeJ := MeJ) (ρJ := ρJ)
    (P := fun n u => |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear)
    (fun n u hu x => hr n u hu.1 hu.2 DrJ D2rJ MeJ ρJ η0 x)
  exact ⟨c, C, K, hc, hcC, hK0, fun n u h1 h2 => hK n u ⟨h1, h2⟩⟩

end centNuisU

end MLEJets.Bridge
