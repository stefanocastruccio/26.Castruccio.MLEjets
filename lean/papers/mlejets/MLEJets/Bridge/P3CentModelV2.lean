import MLEJets.Bridge.P3CentD2Bound
import MLEJets.Bridge.P3L2RepFoldN
import MLEJets.Bridge.Part3SymbDiff

/-!
# `lem:pc-local` (E–G case), (V2): the `u`-derivatives of `r_u` for the centred model

Paper: `supp/part3.tex`, `lem:pc-local` ("`∂_ar_u = (∂_aF_u)_h/F_{0,h}`, `∂_a∂_br_u = (∂_a∂_bF_u)_h/F_{0,h}`, and these
bounds are also the dominating functions that justify `∂Σ = Σ[∂f]`"), Section `sec:unknown` (centred coordinates).

* `P3FoldModelN.D2rN`: `∂_u∂_{u_a}r_u = ∑_b Δ_aΔ_b(d2_{ab})_h/F_{0,h} e_bᵀ` for a second-derivative family `d2`;
* `centModel_r_hasFDerivAt`, `centModel_DrN_hasFDerivAt`: the two `HasFDerivAt` clauses of (V2)
  (`L2PcLocalSymbEnv`) for the `L²(C_h)` representation of `centModel`, at every `u` with `ϑ₀ + Δₙu ∈ Θ'ₙ`, from
  `hasFDerivAt_centF`, `hasFDerivAt_centD` and the dominating bounds `dhi`, `abs_centD2_le` (termwise
  differentiation of the folding sum, `hasFDerivAt_foldSum_loc`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelN

variable {q : ℕ} (M : P3FoldModelN q r d)

/-- **`∂_u∂_{u_a}r_u(ω,ε)`** for the `L²(C_h)` representation of a `P3FoldModelN`, for a family `d2` of second
`ϑ`-derivatives: `∑_b Δₙₐ Δₙ_b (d2_{ab})_h/F_{0,h} · e_bᵀ`. -/
noncomputable def D2rN (d2 : ℕ → P3Vec q → Fin q → Fin q → (Fin d → ℝ) → ℝ) (n : ℕ) (a : Fin q) (u : Fin q → ℝ)
    (_η : P3Vec r) (x : E × Fin 2) : (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ b, (M.Δ n a * M.Δ n b * foldE (M.h n) (d2 n (M.ptS n (WithLp.toLp 2 u)) a b) x.1 /
    M.toFoldCov.F n 0 M.toFoldCov.η0 x.1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b

lemma D2rN_single (d2 : ℕ → P3Vec q → Fin q → Fin q → (Fin d → ℝ) → ℝ) (n : ℕ) (a : Fin q) (u : Fin q → ℝ)
    (η : P3Vec r) (x : E × Fin 2) (b : Fin q) :
    M.D2rN d2 n a u η x (Pi.single b 1) = M.Δ n a * M.Δ n b * foldE (M.h n) (d2 n (M.ptS n (WithLp.toLp 2 u)) a b) x.1 /
      M.toFoldCov.F n 0 M.toFoldCov.η0 x.1 := FinRep.sum_smul_proj_single _ b

/-- `ϑ₀ + Δₙu` in coordinates. -/
lemma pt_toLp_eq (n : ℕ) (u : Fin q → ℝ) :
    M.pt n (WithLp.toLp 2 u) = WithLp.toLp 2 (p3Loc (WithLp.ofLp M.ϑ0) (M.Δ n) u) := by
  ext b; simp [pt, p3Loc]

/-- `𝒰ₙ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ}`, open. -/
lemma isOpen_locSet (n : ℕ) : IsOpen {u : Fin q → ℝ | M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n} := by
  have : {u : Fin q → ℝ | M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n} =
      (fun u => WithLp.toLp 2 (p3Loc (WithLp.ofLp M.ϑ0) (M.Δ n) u)) ⁻¹' M.Θ' n := by
    ext u; simp [M.pt_toLp_eq]
  rw [this]
  exact (M.isOpen n).preimage ((PiLp.continuous_toLp 2 _).comp (continuous_p3Loc _ _))

lemma ptS_of_mem {n : ℕ} {u : Fin q → ℝ} (hu : M.pt n (WithLp.toLp 2 u) ∈ M.Θ' n) :
    M.ptS n (WithLp.toLp 2 u) = WithLp.toLp 2 (p3Loc (WithLp.ofLp M.ϑ0) (M.Δ n) u) := by
  unfold ptS; rw [ite_eq_left hu, M.pt_toLp_eq]

end P3FoldModelN

section centV2

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The second-derivative family of the centred model, `∂_a∂_bf^c = centD2`. -/
noncomputable def centD2N (L : Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℕ → ℝ) :
    ℕ → P3Vec (p + 2) → Fin (p + 2) → Fin (p + 2) → (Fin d → ℝ) → ℝ :=
  fun n v a b ω => centD2 L x₀.2.2 (h n) v a b ω

/-- **(V2), first `HasFDerivAt` clause for `centModel`**: `∂_ur_u = DrN` at every `u` with `ϑ₀ + Δₙu ∈ Θ'ₙ`. -/
theorem centModel_r_hasFDerivAt
    (D2r : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n) (x : E × Fin 2) :
    let M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    let R := M.l2Rep M.DrN D2r Me ρ
    HasFDerivAt (fun v => R.r n v R.η₀ x) (R.Dr n u R.η₀ x) u := by
  intro M R
  set ω := WithLp.ofLp x.1
  set Z := M.toFoldCov.F n 0 M.toFoldCov.η0 x.1
  set θ₀ := WithLp.ofLp M.ϑ0
  let Θc : Set ((Fin (p + 2) → ℝ) × Unit) := {q | WithLp.toLp 2 q.1 ∈ M.Θ' n}
  have hS : IsOpen {t | (t, ()) ∈ Θc} := (M.isOpen n).preimage (PiLp.continuous_toLp 2 _)
  have hG : ∀ q ∈ Θc, ∀ ξ, HasFDerivAt (fun t => M.fθ n (WithLp.toLp 2 (t, q.2).1) ξ)
      (∑ a, M.dθ n (WithLp.toLp 2 q.1) a ξ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) a)
      q.1 := fun q hq ξ =>
    hasFDerivAt_centF hF.smooth hU x₀.2.2 (h n) (v := WithLp.toLp 2 q.1) hq.1.1 ξ
  have hb : ∀ q ∈ Θc, ∀ ξ, |M.fθ n (WithLp.toLp 2 q.1) ξ| ≤ M.B n * (1 + ‖ξ‖) ^ (-M.s n) ∧
      ∀ a, |M.dθ n (WithLp.toLp 2 q.1) a ξ| ≤ M.B n * (1 + ‖ξ‖) ^ (-M.s n) := fun q hq ξ =>
    ⟨M.abs_f_le n hq ξ, fun a => M.dhi n _ hq a ξ⟩
  have hu' : (p3Loc θ₀ (M.Δ n) u, ()) ∈ Θc := by
    show _ ∈ M.Θ' n; rw [← M.pt_toLp_eq]; exact hu
  have core := ((hasFDerivAt_foldSum_loc (G := fun q => M.fθ n (WithLp.toLp 2 q.1))
    (G1 := fun q a => M.dθ n (WithLp.toLp 2 q.1) a) (M.s_gt n) (M.hh n) (M.B_nonneg n) hS hG hb
    θ₀ (M.Δ n) u hu' ω).mul_const Z⁻¹).sub_const 1
  have hnhds := (M.isOpen_locSet n).mem_nhds hu
  refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
    (clm_ext_single fun a => ?_)
  · show M.toFoldCov.F n (WithLp.toLp 2 v) M.toFoldCov.η0 x.1 / Z - 1 = _
    show foldE (M.h n) (M.fθ n (M.ptS n (WithLp.toLp 2 v))) x.1 / Z - 1 = _
    rw [M.ptS_of_mem hv, div_eq_mul_inv]; rfl
  · change Z⁻¹ * (∑ b, _ : (Fin (p + 2) → ℝ) →L[ℝ] ℝ) (Pi.single a 1) = M.DrN n u M.η0 x (Pi.single a 1)
    rw [FinRep.sum_smul_proj_single, P3FoldModelN.DrN_single, M.ptS_of_mem hu]
    unfold foldE; ring

/-- **(V2), second `HasFDerivAt` clause for `centModel`**: `∂_u(∂_{u_a}r_u) = D2rN centD2N` at every `u` with
`ϑ₀ + Δₙu ∈ Θ'ₙ`. -/
theorem centModel_DrN_hasFDerivAt (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n) (x : E × Fin 2) (a : Fin (p + 2)) :
    let M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
    HasFDerivAt (fun v => M.DrN n v M.η0 x (Pi.single a 1)) (M.D2rN (centD2N L x₀ h) n a u M.η0 x) u := by
  intro M
  set ω := WithLp.ofLp x.1
  set Z := M.toFoldCov.F n 0 M.toFoldCov.η0 x.1
  set θ₀ := WithLp.ofLp M.ϑ0
  obtain ⟨K, hK0, hK⟩ := abs_centD2_le hE hF hU hUc hx₀ hLS
  set c := 1 + 2 * |Real.log (1 / h n)|
  set B' := max (M.B n) (K * c ^ 2)
  have hB' : 0 ≤ B' := (M.B_nonneg n).trans (le_max_left _ _)
  let Θc : Set ((Fin (p + 2) → ℝ) × Unit) := {q | WithLp.toLp 2 q.1 ∈ M.Θ' n}
  have hS : IsOpen {t | (t, ()) ∈ Θc} := (M.isOpen n).preimage (PiLp.continuous_toLp 2 _)
  have hG : ∀ q ∈ Θc, ∀ ξ, HasFDerivAt (fun t => M.dθ n (WithLp.toLp 2 (t, q.2).1) a ξ)
      (∑ b, centD2N L x₀ h n (WithLp.toLp 2 q.1) a b ξ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) b) q.1 := fun q hq ξ =>
    hasFDerivAt_centD hF.smooth hU x₀.2.2 (h n) (v := WithLp.toLp 2 q.1) hq.1.1 a ξ
  have hb : ∀ q ∈ Θc, ∀ ξ, |M.dθ n (WithLp.toLp 2 q.1) a ξ| ≤ B' * (1 + ‖ξ‖) ^ (-M.s n) ∧
      ∀ b, |centD2N L x₀ h n (WithLp.toLp 2 q.1) a b ξ| ≤ B' * (1 + ‖ξ‖) ^ (-M.s n) := fun q hq ξ =>
    ⟨(M.dhi n _ hq a ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), fun b =>
      (hK (h n) _ hq a b ξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hu' : (p3Loc θ₀ (M.Δ n) u, ()) ∈ Θc := by
    show _ ∈ M.Θ' n; rw [← M.pt_toLp_eq]; exact hu
  have core := ((hasFDerivAt_foldSum_loc (G := fun q => M.dθ n (WithLp.toLp 2 q.1) a)
    (G1 := fun q b => centD2N L x₀ h n (WithLp.toLp 2 q.1) a b) (M.s_gt n) (M.hh n) hB' hS hG hb
    θ₀ (M.Δ n) u hu' ω).mul_const Z⁻¹).const_mul (M.Δ n a)
  have hnhds := (M.isOpen_locSet n).mem_nhds hu
  refine (core.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun v hv => ?_)).congr_fderiv
    (clm_ext_single fun b => ?_)
  · show M.DrN n v M.η0 x (Pi.single a 1) = _
    rw [P3FoldModelN.DrN_single, M.ptS_of_mem hv]; unfold foldE; ring
  · change M.Δ n a * (Z⁻¹ * (∑ c, _ : (Fin (p + 2) → ℝ) →L[ℝ] ℝ) (Pi.single b 1)) =
      M.D2rN (centD2N L x₀ h) n a u M.η0 x (Pi.single b 1)
    rw [FinRep.sum_smul_proj_single, P3FoldModelN.D2rN_single, M.ptS_of_mem hu]
    unfold foldE; ring

end centV2

end MLEJets.Bridge
