import MLEJets.Bridge.GridCentNuisCnRepU_51j
import MLEJets.Bridge.GridCentNuisSymbU_51j
import MLEJets.Bridge.GridCentNuisE_K51d
import MLEJets.Bridge.P3CentModelUNear
import MLEJets.Bridge.P3CentModelULocal

/-!
# G1' groundwork: near-set (E) for the UNCLIPPED centred nuisance model

Re-run on `centNuisCovU` of `cnF0_eq`, `cnDr_measurable` (`GridCentNuisSymb50j`), `cnD2r`, `cnRepJ`, `cnDr_eq_smul`
(`GridCentNuisE50j`), `cnDr_bound_K` (`GridCentNuisSymb_K51d`), `cnRepJ_ept_K`, `cnRepJ_HE_near_K`
(`GridCentNuisE_K51d`), names suffixed `U`, on the near set of `A_h⁻¹U`

  `cnNearU_K K₀ = {u : A_h(ϑ₀+Δₙu) ∈ U, |Δ_ββu_β| < ε₀/2, |Δ_ββu_β|log(1/h) ≤ K₀}`

(the `β`-clip `|β-β₀| < ε₀/2` is explicit; there is no distance condition). Inputs: the uniform folded bounds
`centNuisFold_ratio{,2}_le_KU` (K(i) at `η₀`), the slice-level derivatives `centModelU_r_hasFDerivAt`,
`centModelU_DrN_hasFDerivAt` (44l).

* **`cnDr_bound_KU`**: `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` on `cnNearU_K K₀`, every `η`;
* **`cnRepJ_ept_KU`**, **`cnRepJ_HE_near_KU`**: (E) for `cnRepJU Cs` on `cnNearU_K K₀ × H`, `Cs ≥ C_b`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section kBU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The near set of the unclipped centred nuisance model:
`{u : A_h(ϑ₀+Δₙu) ∈ U, |Δ_ββu_β| < ε₀/2, |Δ_ββu_β| log(1/h) ≤ K₀}`. -/
abbrev cnNearU_K (Knear : ℝ) : ℕ → Set (Fin (p + 2) → ℝ) := fun n =>
  {u | (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
    (|Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
    |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear)}

/-- `F_{0,η₀}` of the nuisance representation is `(f_{ϑ₀,η₀})_h`. -/
lemma cnF0_eqU (n : ℕ) :
    cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n = foldE (h n) (fun ω => Real.exp (L η0 x₀ ω)) :=
  centSlice_F_zeroU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem n

/-- `x ↦ ∂_{u_a}r_{u,η}(x)` is measurable for every `u`, `η`. -/
lemma cnDr_measurableU (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (a : Fin (p + 2)) :
    Measurable (fun x : E × Fin 2 => cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)) := by
  set S := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have he : cnH H η0 η ∈ H := cnH_mem hH.η0_mem η
  have hv : cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)) ∈ U := S.ptS_mem n _
  have hg : Measurable (S.dθ n (S.ptS n (WithLp.toLp 2 u)) a) := by
    show Measurable fun ω => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u))) ω) *
      pd (L (cnH H η0 η)) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u))) (centLin (h n) (EuclideanSpace.single a 1)) ω
    exact ((hH.E _ he).cont _ hv).measurable.mul (measurable_pd_of_mem (hH.E _ he) (hH.F _ he) hU hv _)
  unfold cnDrU
  simp_rw [FinRep.sum_smul_proj_single]
  exact (((P3FoldModelN.foldE_meas hg (S.h n)).comp measurable_fst).const_mul _).div
    ((S0.F_zero_meas n).comp measurable_fst)

/-- The `η`-dependent second-derivative field: `κ_η · D2rN` of the slice at `η`. -/
noncomputable def cnD2rU (n : ℕ) (a : Fin (p + 2)) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (Fin (p + 2) → ℝ) →L[ℝ] ℝ :=
  centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x •
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).D2rN (centD2N (L (cnH H η0 η)) x₀ h) n a u η x

/-- **The joint representation with `η`-dependent derivative fields** (`∂_ur = cnDrU`, `∂²_ur = cnD2rU`). -/
noncomputable def cnRepJU (Cs : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (cnMe (γ := γ) Δ h Cs) (l2RhoD h)

lemma cnRepJ_η₀U (Cs : ℝ) : (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).η₀ = η0 := rfl

/-- `cnDrU = κ_η · DrN` of the slice at `η`. -/
lemma cnDr_eq_smulU (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x =
      centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x •
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).DrN n u η x := by
  set S := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have hF : 0 < S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 := S.F_zero_pos n x.1
  have h0 : 0 < S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := S0.F_zero_pos n x.1
  have hκ : centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x =
      S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := rfl
  rw [hκ]
  unfold cnDrU P3FoldModelN.DrN
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1
  change Δ n a * foldE (h n) (S.dθ n (S.ptS n (WithLp.toLp 2 u)) a) x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 =
    S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 *
      (Δ n a * foldE (h n) (S.dθ n (S.ptS n (WithLp.toLp 2 u)) a) x.1 / S.toFoldCov.F n 0 S.toFoldCov.η0 x.1)
  field_simp

/-- **The first-order symbol bound of the nuisance representation, uniformly in `η`** (`lem:pc-nuis`(i)):
on the near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ K₀}`, `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` for every `η`
(the slice at `η` is read at `cnH η ∈ H`). -/
theorem cnDr_bound_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear →
      ∀ (η : P3Vec r) (x : E × Fin 2) (a : Fin (p + 2)),
      |cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)| ≤
        K * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := by
  obtain ⟨K, hK, hR⟩ := centNuisFold_ratio_le_KU Knear hKnear hH hU hx₀ (hKη η0 hH.η0_mem)
  refine ⟨K, hK, fun n u hu hβ hδ η x a => ?_⟩
  set S := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η
  have hv : S.ptS n (WithLp.toLp 2 u) = S.pt n (WithLp.toLp 2 u) := by
    simp only [P3FoldModelN.ptS]; exact ite_eq_left hu
  have hmem : cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)) ∈ U := S.ptS_mem n _
  have e : (jetOf (S.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
      Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
    centModelU_beta_sub (hH.E _ (cnH_mem hH.η0_mem η)) (hH.F _ (cnH_mem hH.η0_mem η)) hU hx₀ (hH.logScale _ (cnH_mem hH.η0_mem η)) (hKη _ (cnH_mem hH.η0_mem η)) N η Δ noise h m hΔ hh hh1 hm n u
  have hβ' : |(jetOf (S.ptS n (WithLp.toLp 2 u))).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by
    rw [hv, e]; exact hβ
  have hδ' : |(jetOf (S.ptS n (WithLp.toLp 2 u))).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by
    rw [hv, e]; exact hδ
  have hb := hR (h n) (hh n) (hh1 n) _ hmem hβ' hδ' (cnH H η0 η) (cnH_mem hH.η0_mem η) a (WithLp.ofLp x.1)
  unfold cnDrU
  rw [FinRep.sum_smul_proj_single, cnF0_eqU]
  show |Δ n a * foldSum (h n) (fun ω' => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u))) ω') *
      pd (L (cnH H η0 η)) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)))
        (centLin (h n) (EuclideanSpace.single a 1)) ω') (WithLp.ofLp x.1) /
      foldSum (h n) (fun ω => Real.exp (L η0 x₀ ω)) (WithLp.ofLp x.1)| ≤ _
  rw [mul_div_assoc, abs_mul, abs_of_pos (hΔ n a)]
  have := mul_le_mul_of_nonneg_left hb (hΔ n a).le
  linarith

theorem cnRepJ_ept_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ n (u : Fin (p + 2) → ℝ),
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear →
      ∀ η ∈ H, (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).Ept n u η := by
  obtain ⟨K, hK, hb1⟩ := cnDr_bound_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear (γ := γ)
  obtain ⟨K2, hK2, hR2⟩ := centNuisFold_ratio2_le_KU Knear hKnear hHU hU hx₀ (hKη η0 hH.η0_mem)
  refine ⟨max (max K K2) 1, by positivity, fun Cs hCs n u hu hβ hδ η hη x => ?_⟩
  have hCK : K ≤ Cs := (le_max_left _ _).trans ((le_max_left _ _).trans hCs)
  have hCK2 : K2 ≤ Cs := (le_max_right _ _).trans ((le_max_left _ _).trans hCs)
  have hC1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have he : cnH H η0 η ∈ H := cnH_mem hH.η0_mem η
  set S := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set κ := centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x
  have hS : S.pt n (WithLp.toLp 2 u) ∈ S.Θ' n := hu
  have hEnv : ∀ a, 0 ≤ Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1) := fun a =>
    mul_nonneg (hΔ n a).le (centEnv_nonneg _ a _)
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · -- `∂_ur = cnDrU`
    have h1 := centModelU_r_hasFDerivAt (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η Δ noise h m hΔ
      hh hh1 hm (S.D2rN (centD2N (L (cnH H η0 η)) x₀ h)) (cnMe (γ := γ) Δ h Cs) (l2RhoD h) n u hS x
    have e : (fun v => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n v η x) = fun v =>
        κ * (S.l2Rep S.DrN (S.D2rN (centD2N (L (cnH H η0 η)) x₀ h)) (cnMe (γ := γ) Δ h Cs) (l2RhoD h)).r n v η x +
          (κ - 1) := funext fun v => by
      unfold cnRepJU
      rw [centNuisRep_r_rebaseU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η (DrS := S.DrN)
        (D2rS := S.D2rN (centD2N (L (cnH H η0 η)) x₀ h)) (MS := cnMe (γ := γ) Δ h Cs) (ρS := l2RhoD h)]
      ring
    show HasFDerivAt (fun v => (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n v η x)
      (cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) u
    rw [e, cnDr_eq_smulU]
    exact (h1.const_mul κ).add_const _
  · -- `∂_u∂_{u_a}r = cnD2rU`
    have h2 := centModelU_DrN_hasFDerivAt (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η Δ noise h m hΔ
      hh hh1 hm n u hS x a
    have e : (fun v => cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n v η x (Pi.single a 1)) = fun v =>
        κ * S.DrN n v η x (Pi.single a 1) := funext fun v => by
      rw [cnDr_eq_smulU]; rfl
    show HasFDerivAt (fun v => cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n v η x (Pi.single a 1))
      (cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n a u η x) u
    rw [e]
    exact h2.const_mul κ
  · -- first-order bound
    have := hb1 n u hu hβ hδ η x a
    show |cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)| ≤
      Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))
    exact this.trans (mul_le_mul_of_nonneg_right hCK (hEnv a))
  · -- second-order bound
    have hv : S.ptS n (WithLp.toLp 2 u) = S.pt n (WithLp.toLp 2 u) := by
      simp only [P3FoldModelN.ptS]; exact ite_eq_left hS
    have hmem : cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)) ∈ U := S.ptS_mem n _
    have e : (jetOf (S.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
        Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
      centModelU_beta_sub (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η Δ noise h m hΔ hh hh1 hm n u
    have hβ' : |(jetOf (S.ptS n (WithLp.toLp 2 u))).2.2 - x₀.2.2| < cmEps d x₀ / 2 := by
      rw [hv, e]; exact hβ
    have hδ' : |(jetOf (S.ptS n (WithLp.toLp 2 u))).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by
      rw [hv, e]; exact hδ
    have hb := hR2 (h n) (hh n) (hh1 n) _ hmem hβ' hδ' (cnH H η0 η) he a b (WithLp.ofLp x.1)
    have hF : 0 < S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 := S.F_zero_pos n x.1
    have h0 : 0 < S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := S0.F_zero_pos n x.1
    have hκ : κ = S.toFoldCov.F n 0 S.toFoldCov.η0 x.1 / S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 := rfl
    have key : ∀ A Fη F0 : ℝ, 0 < Fη → 0 < F0 → Fη / F0 * (A / Fη) = A / F0 := fun A Fη F0 h1 h2 => by
      field_simp
    have hF0 : S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 = foldE (h n) (fun ω => Real.exp (L η0 x₀ ω)) x.1 := by
      rw [show S0.toFoldCov.F n 0 S0.toFoldCov.η0 x.1 = cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl,
        cnF0_eqU]
    show |cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n a u η x (Pi.single b 1)| ≤
      Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) * (Cs * (Δ n b * centEnv γ (h n) b (WithLp.ofLp x.1)))
    unfold cnD2rU
    rw [show ∀ (c : ℝ) (f : (Fin (p + 2) → ℝ) →L[ℝ] ℝ) (w : Fin (p + 2) → ℝ), (c • f) w = c * f w from
      fun c f w => rfl, P3FoldModelN.D2rN_single]
    rw [show centNuisKappaU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η x = κ from rfl, hκ, key _ _ _ hF h0, hF0]
    show |Δ n a * Δ n b * foldSum (h n) (centD2 (L (cnH H η0 η)) x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)) a b)
        (WithLp.ofLp x.1) / foldSum (h n) (fun ω => Real.exp (L η0 x₀ ω)) (WithLp.ofLp x.1)| ≤ _
    rw [mul_div_assoc, abs_mul, abs_of_pos (mul_pos (hΔ n a) (hΔ n b))]
    have hea := centEnv_nonneg (γ := γ) (h n) a (WithLp.ofLp x.1)
    have heb := centEnv_nonneg (γ := γ) (h n) b (WithLp.ofLp x.1)
    have hΔab := mul_pos (hΔ n a) (hΔ n b)
    have hC2 : K2 ≤ Cs * Cs := hCK2.trans (le_mul_of_one_le_left (by linarith) hC1)
    calc Δ n a * Δ n b * |_| ≤ Δ n a * Δ n b * (K2 * (centEnv γ (h n) a (WithLp.ofLp x.1) *
          centEnv γ (h n) b (WithLp.ofLp x.1))) := mul_le_mul_of_nonneg_left hb hΔab.le
      _ ≤ Δ n a * Δ n b * ((Cs * Cs) * (centEnv γ (h n) a (WithLp.ofLp x.1) *
          centEnv γ (h n) b (WithLp.ofLp x.1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 (mul_nonneg hea heb)) hΔab.le
      _ = _ := by ring

/-- **(E) `HE` on (near set) × `H`** for `cnRepJU Cs`, `Cs ≥ C_b`. -/
theorem cnRepJ_HE_near_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs →
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HE
        (cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear) H := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear hHU
  exact ⟨Cb, hCb, fun Cs hCs => Eventually.of_forall fun n u hu η hη => hE Cs hCs n u hu.1 hu.2.1 hu.2.2 η hη⟩

end kBU

end MLEJets.Bridge
