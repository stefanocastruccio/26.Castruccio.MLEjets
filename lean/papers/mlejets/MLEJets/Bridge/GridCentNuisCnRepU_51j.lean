import MLEJets.Bridge.GridCentNuisRepU_51j
import MLEJets.Bridge.P3CentModelUGlobal

/-!
# G1' groundwork: the representation `cnRep` of the UNCLIPPED centred grid model with nuisance

Re-run on `centNuisCovU` of the `cnRep` section of `P3CentNuisRep.lean` (names suffixed `U`): `cnF0U`, `cnDrU`,
`cnRepSU`, `cnRepU`, `cnRep_sameBaseU`, `cnRep_localMU`, `cnRep_regU`, `cnRep_whitensU`, `cnRep_regCU`, `cnRep_hF5U`,
`cnRep_hWU`, `cnVU`, `cnDSigU`, `cnRep_repBU`; and the slice-level `centModelU_chrW` (the Christoffel bound for the
representations of `centModelU`, as `centModel_chrW`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin GaussianLean.Christoffel MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section localCsU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The Christoffel bound for every representation of `centModelU` (any `Dr`, `D2r`, envelopes, radius). -/
theorem centModelU_chrW {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Dr D2r Me ρ n x,
      chrW (((centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).l2Rep Dr D2r Me ρ).φ n) x ≤ C₀ := by
  set M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
  obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  exact M.l2Rep_chrW_bounded hf0 hc (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hA (fun η => (hg η).1) (fun η => (hg η).2.2)

end localCsU

section cnRepU

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `F_{0,η₀} = (f_{ϑ₀,η₀})_h`, as the slice `centSlice η₀` writes it. -/
noncomputable abbrev cnF0U (n : ℕ) : E → ℝ :=
  (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n 0
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0

/-- `∂_ur_{u,η}` of the nuisance representation: `∑ₐ Δ_aa(∂_aF^c_{u,η})_h/F_{0,η₀}·e_aᵀ`. -/
noncomputable def cnDrU (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) : (Fin (p + 2) → ℝ) →L[ℝ] ℝ :=
  ∑ a, (Δ n a * foldE (h n) ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).dθ n
      ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS n (WithLp.toLp 2 u)) a) x.1 /
    cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) a

/-- The slice representation at `η₀` (`centSlice η₀`, envelopes `cnMe`, radius `dist(ω,Λ_h^*)`). -/
noncomputable def cnRepSU (Cs : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).l2Rep
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).DrN
    ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).D2rN (centD2N (L (cnH H η0 η0)) x₀ h))
    (cnMe (γ := γ) Δ h Cs) (l2RhoD h)

lemma cnRepS_η₀U (Cs : ℝ) : (cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).η₀ = η0 := rfl

lemma cnF_eta0U (n : ℕ) (u : P3Vec (p + 2)) (ω : E) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η0 ω =
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.F n u
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).toFoldCov.η0 ω := by
  rw [centSliceU_η0]; rfl

/-- **The `L²(C_h)` representation of the centred model with nuisance**, at `η₀`: the slice representation with
`r_{u,η} = F_{u,η}/F_{0,η₀} - 1` and `∂_ur = cnDrU` at every `η`. -/
noncomputable def cnRepU (Cs : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  { cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs with
    r := fun n u η x => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 u) η x.1 /
      cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 - 1
    r_zero := fun n x => by
      rw [cnRepS_η₀U, WithLp.toLp_zero, cnF_eta0U, div_self ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
        η0).F_zero_pos n x.1).ne', sub_self]
    Dr := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm }

lemma cnRep_η₀U (Cs : ℝ) : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).η₀ = η0 := rfl

lemma cnRep_rU (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (x : E × Fin 2) :
    (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).r n u η x =
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 u) η x.1 /
        cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 - 1 := rfl

/-- `cnRepU` and the slice representation agree at `η₀`. -/
theorem cnRep_sameBaseU (Cs : ℝ) :
    L2Rep.SameBase (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs)
      (cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs) where
  ν := rfl
  φ := rfl
  M := rfl
  ρ := rfl
  r n u := by
    funext x
    rw [cnRep_rU, cnRep_η₀U, cnF_eta0U]
    rfl
  Dr n u := by
    funext x
    rw [cnRep_η₀U]
    rfl
  D2r n a u := rfl

theorem cnRep_localMU {Cs : ℝ} (hL : (cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).LocalM) :
    (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).LocalM :=
  (cnRep_sameBaseU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).localM hL

theorem cnRep_regU {Cs : ℝ} (hR : (cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Reg) :
    (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Reg :=
  (cnRep_sameBaseU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).reg hR

/-- **Whitening** of `Σ(u,η)` of the nuisance model in the coordinates of `η₀`. -/
theorem cnRep_whitensU (Cs : ℝ) :
    (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).WhitensCov
      (fun n u η => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) η)
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW := by
  intro n
  set S := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set C := centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
  have hWW' : S.sqrtW n * (S.sqrtW n)ᵀ =
      specCov (volume.restrict (Ch (h n))) (S.toFoldCov.x n) (cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n) := by
    have h1 := S.sqrtW_mul n
    unfold P3FoldCov.Sig at h1
    rw [h1, specCov_indicator_Ch]
    rfl
  refine ⟨S.sqrtW_unit n, ?_, fun u η => ?_⟩
  · rw [cnRep_η₀U]; show _ = C.Sig n (WithLp.toLp 2 0) η0
    have h1 := S.sqrtW_mul n
    unfold P3FoldCov.Sig at h1 ⊢
    rw [show C.F n (WithLp.toLp 2 0) η0 = S.toFoldCov.F n 0 S.toFoldCov.η0 from funext fun ω => by
      rw [WithLp.toLp_zero]; exact cnF_eta0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ω]
    exact h1
  · have key := whiten_csBasis (S.F_zero_pos n) (S.F_zero_meas n) (S.toFoldCov.F_int n 0 _) _ _ (S.sqrtW_unit n)
      hWW' (C.F_int n (WithLp.toLp 2 u) η)
    beta_reduce
    unfold P3FoldCov.Sig
    rw [specCov_indicator_Ch]
    exact key

lemma cnRep_νU (Cs : ℝ) : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).ν =
    fun n => csMeas (volume.restrict (Ch (h n) : Set E)) := rfl

lemma cnRep_ρU (Cs : ℝ) : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).ρ = l2RhoD h := rfl

lemma cnRep_MU (Cs : ℝ) : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).M = cnMe (γ := γ) Δ h Cs := rfl

/-- `F_{u,η} = (f_{A_h(ϑ₀^c+Δu),η})_h` is measurable. -/
lemma cnF_measU (n : ℕ) (u : P3Vec (p + 2)) (η : P3Vec r) :
    Measurable ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η) :=
  P3FoldModelN.foldE_meas ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).fθ_meas n _
    ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS_mem n u)) _

/-- `∂_ar_{0,η} = Δ_aa(∂_aF^c_{0,η})_h/F_{0,η₀}`. -/
lemma cnRep_dr0U (Cs : ℝ) (n : ℕ) (a : Fin (p + 2)) (η : P3Vec r) (x : E × Fin 2) :
    (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).dr n a 0 η x =
      Δ n a * (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a x.1 /
        cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 := by
  show cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n 0 η x (Pi.single a 1) = _
  unfold cnDrU
  rw [FinRep.sum_smul_proj_single, WithLp.toLp_zero,
    (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).ptS_zero]
  rfl

/-- **The measurability side conditions of (c)** at every `η`. -/
theorem cnRep_regCU (Cs : ℝ) (η : P3Vec r) : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).RegC η := by
  have hof : Measurable fun x : E × Fin 2 => x.1 := measurable_fst
  have hF0 := (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).F_zero_meas
  refine ⟨fun n => measurable_l2RhoD h n, fun n => ?_, fun n a => ?_⟩
  · show AEStronglyMeasurable (fun x : E × Fin 2 =>
      (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n (WithLp.toLp 2 0) η x.1 /
        cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 - 1) _
    exact ((((cnF_measU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n _ η).comp hof).div ((hF0 n).comp hof)).sub_const
      1).aestronglyMeasurable
  · have e : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).dr n a 0 η = fun x =>
        Δ n a * (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a x.1 /
          cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 :=
      funext (cnRep_dr0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs n a η)
    rw [e]
    exact ((((P3FoldModelN.foldE_meas ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).dθ_meas n a)
      (h n)).comp hof).const_mul _).div ((hF0 n).comp hof)).aestronglyMeasurable

/-- **(F5)** for `cnRepU` (Christoffel bound of the slice at `η₀`, `ν{ρ ≤ A} ≤ 2(2A)^d`). -/
theorem cnRep_hF5U {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs : ℝ) :
    ∃ C₀, (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HF5 C₀ d := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨C₀, hC₀, hchr⟩ := centModelU_chrW (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid
  exact l2Std_hF5 hh (cnRep_νU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs)
    (cnRep_ρU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs) hC₀ fun n x => by
      show chrW ((cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).φ n) x ≤ C₀
      unfold cnRepSU centSliceU
      exact hchr _ _ _ _ n x

theorem cnRep_hWU (Cs : ℝ) : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HW (wN γ') := by
  have := hH.γ'_gt
  exact l2Std_hW hh (cnRep_νU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs)
    (cnRep_ρU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs) (by linarith)

/-- `(∂_aF^c_{0,η})_h` is integrable on `C_h`. -/
lemma cnDF_intU (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    IntegrableOn ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).dF n η a) (Ch (h n) : Set E) := by
  set M := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η
  refine Measure.integrableOn_of_bounded (M := M.B n * foldOneConst 1 (M.s n) d) (volume_Ch_ne_top _)
    (P3FoldModelN.foldE_meas (M.dθ_meas n a) _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_foldSum_le (M.s_gt n) (M.hh n) (fun ξ => M.dhi n _ (M.mem0 n) a ξ) _).trans
    (mul_le_mul_of_nonneg_left (foldSum_wpow_le (M.s_gt n) (M.hh n) (M.hh1 n) _) (M.B_nonneg n))

/-- The factor `V` of `Σ(0,η₀)` (that of the slice at `η₀`), typed on `ℝ^{Nₙ}`. -/
noncomputable def cnVU (n : ℕ) : Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW n

/-- `Σ'_a(η) = Δ_aa Σ[(∂_aF^c_{0,η})_h]`, typed on `ℝ^{Nₙ}`. -/
noncomputable def cnDSigU (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) : Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Δ n a •
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n η a

/-- **`V⁻¹Σ'_a(η)V⁻ᵀ = B_a(η)`** for the nuisance model (the `repB` link of `P3PaperHypNuisL2`). -/
theorem cnRep_repBU (Cs : ℝ) (n : ℕ) (a : Fin (p + 2)) (η : P3Vec r) :
    (cnVU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n)⁻¹ * cnDSigU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η a *
      ((cnVU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n)⁻¹)ᵀ =
      (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Beta n a η := by
  set S := centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set C := centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
  set F0 := cnF0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n
  have hF0 : ∀ ω, F0 ω ≠ 0 := fun ω => (S.F_zero_pos n ω).ne'
  have hgw : (fun ω => Δ n a * C.dF n η a ω / F0 ω * F0 ω) = fun ω => Δ n a * C.dF n η a ω := by
    funext ω; rw [div_mul_cancel₀ _ (hF0 ω)]
  have hgm : AEStronglyMeasurable (fun ω => Δ n a * C.dF n η a ω / F0 ω) (volume.restrict (Ch (h n) : Set E)) :=
    (((P3FoldModelN.foldE_meas ((centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).dθ_meas n a)
      (h n)).const_mul _).div (S.F_zero_meas n)).aestronglyMeasurable
  have hint : Integrable (fun ω => Δ n a * C.dF n η a ω / F0 ω * F0 ω) (volume.restrict (Ch (h n) : Set E)) := by
    rw [hgw]; exact (cnDF_intU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n η a).const_mul _
  have key := l2Mat_csBasis (μ := volume.restrict (Ch (h n) : Set E)) (w := F0) (fun ω => (S.F_zero_pos n ω).le)
    (S.F_zero_meas n) hgm hint (S.toFoldCov.x n) (S.sqrtW n)⁻¹
  rw [hgw, specCov_const_mul, ← specCov_indicator_Ch] at key
  have e : (cnRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs).Beta n a η =
      l2Mat (csMeas (volume.restrict (Ch (h n) : Set E))) (csBasis F0 (S.toFoldCov.x n) (S.sqrtW n)⁻¹)
        (fun p => Δ n a * C.dF n η a p.1 / F0 p.1) := by
    show l2Mat _ _ _ = _
    congr 1
    funext x
    exact cnRep_dr0U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs n a η x
  rw [e, key]
  rfl

end cnRepU

end MLEJets.Bridge
