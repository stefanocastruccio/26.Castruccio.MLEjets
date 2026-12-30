import MLEJets.Bridge.P3CentModelURatio

/-!
# The near-region inputs of `thm:grid` (unknown smoothness) for the unclipped centred model

Paper: `supp/part3.tex`, `lem:pc-symb`(b), `lem:pc-near`, `lem:pc-K` (spectrum part), `sec:unknown`.

Re-run of the near-region inputs of `grid_paper_globalmle_unknown` (`GridCentNearSymb.lean`) on `centModelU`
(`Θ'ₙ = A_h⁻¹U`), with the ratio bounds of `P3CentModelURatio.lean` (from the uniform `ass:K`(i), no distance
clipping):

* `centModelU_r_hasFDerivAt`: (V2), first `HasFDerivAt` clause, for `centModelU`;
* `cgMU`, `centGridU`: the unclipped centred grid model and its grid (same atoms/hypotheses as `cgM`, `centGrid`);
* `cgMU_pt`, `cgMU_fuN_of_mem` (for `Θ ⊆ U` only), `cgMU_fuN_zero`;
* `centPcSymbNearU`: `P3PcSymbNear` on `P3near(2, centU Θ')` for any `Θ' ⊆ U`;
* `centPcKSpecU`: `P3PcKSpec` on `P3near(1, S)`, any `S`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section centV2U

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **(V2), first `HasFDerivAt` clause for `centModelU`**: `∂_ur_u = DrN` at every `u` with `ϑ₀ + Δₙu ∈ Θ'ₙ`. -/
theorem centModelU_r_hasFDerivAt
    (D2r : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
      (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).Θ' n) (x : E × Fin 2) :
    let M := centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm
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
    hasFDerivAt_centF hF.smooth hU x₀.2.2 (h n) (v := WithLp.toLp 2 q.1) hq ξ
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

end centV2U

section CentU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- The unclipped centred model with the norming `Δ_h = diag(J_h)^{-1/2}` of `thm:lanS`. -/
abbrev cgMU : P3FoldModelN (p + 2) r d :=
  centModelU hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm

/-- **The grid of the unclipped centred model with the paper's atoms** (`ass:K` on the raw parameter set `Θ`). -/
abbrev centGridU (Θ : Set (Jet p))
    (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :=
  (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).gridN A ((volume (closure Dd)).toReal / (2 * π) ^ d)
    (fun _ => AssE L x₀ U ∧ AssF L x₀ U γ) (centAssKi L U γ)
    (∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => centDelta Dd L x₀ h n a) (max 1 ((d : ℝ) / 2)))
    (∃ C, ∀ n a, ∀ ω ∈ gridCube (d := d) (h n) 0, |centSym L x₀ (h n) a ω| ≤ C * centEnv γ (h n) a ω)
    (fun _ => False) False (centBandK L x₀ Θ h) (centKiii L x₀ Θ h (centDelta Dd L x₀ h))

variable (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

lemma cgMU_pt (n : ℕ) (u : P3Vec (p + 2)) :
    (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n u =
      ofJet x₀ + WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b) := rfl

/-- On `Θ ⊆ U`, the density at `u ∈ centU Θ` is `exp L(A_h(ϑᶜ₀ + Δu))`. -/
lemma cgMU_fuN_of_mem (hΘ : Θ ⊆ U) {n : ℕ}
    {u : P3Vec (p + 2)} (hu : u ∈ centU x₀ Θ h (centDelta Dd L x₀ h) n) :
    (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN n u =
      fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ +
        WithLp.toLp 2 (fun b => centDelta Dd L x₀ h n b * WithLp.ofLp u b))) ξ) := by
  have hmem : (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n u ∈
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).Θ' n := by
    exact hΘ hu
  unfold P3FoldModelN.fuN P3FoldModelN.ptS
  rw [ite_eq_left hmem]
  rfl

lemma cgMU_fuN_zero (n : ℕ) :
    (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN n 0 = fun ξ => Real.exp (L x₀ ξ) := by
  unfold P3FoldModelN.fuN
  rw [P3FoldModelN.ptS_zero]
  funext ξ
  show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ξ) = _
  rw [cent_ofJet]

/-- **`P3PcSymbNear` for the centred grid** (`lem:pc-symb`(b) on the near region, as used in `lem:pc-near`): on
`P3near(2, centU Θ')` with `Θ' ⊆ U ∩ B(ϑ₀,1)`, for small `h`: `F_{0,h} > 0` on `C_h`, `r_u` is differentiable in `u`
with derivative `∂_ur_u = DrN` (`centModel_r_hasFDerivAt`), and `|∂_ar_u| ≤ C_bΔ_aaM^h_a` with `M^h = centEnv`
(`centModel_ratio_bounds_K`, `|Δ_ββu_β|log(1/h) < 2`; the `β`-clipping `|β-β₀| < ε₀/2` holds once
`2/log(1/h) ≤ ε₀/2`). -/
theorem centPcSymbNearU (htend : Tendsto h atTop (𝓝 0)) {Θ' : Set (Jet p)}
    (hΘ' : Θ' ⊆ U) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      P3PcSymbNear (centGridU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A) h
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN
        (fun n v ω => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).DrN n v η0 (WithLp.toLp 2 ω, 0))
        (fun n a ω => centEnv γ (h n) a ω) Cb
        (P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
          (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) (centU x₀ Θ' h (centDelta Dd L x₀ h))) := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  obtain ⟨Cb, hCb, hR⟩ := centModelU_ratio_bounds_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 2 (by norm_num)
  refine ⟨Cb, hCb, fun _ => ?_⟩
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (4 / cmEps d x₀))
  filter_upwards [hLev] with n hn ω _
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL4 : 4 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨(M.F_zero_pos n (WithLp.toLp 2 ω)).ne', fun v hv => ?_⟩
  obtain ⟨hvU, hvβ⟩ := hv
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| < 2 / Real.log (1 / h n) := by
    rw [mul_one] at hvβ; exact hvβ
  have hβL : |centDelta Dd L x₀ h n (iBeta p) * v (iBeta p)| * Real.log (1 / h n) ≤ 2 :=
    ((lt_div_iff₀ hLpos).1 hvβ').le
  have h2L : 2 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL4
    linarith
  have hmem : M.pt n (WithLp.toLp 2 v) ∈ M.Θ' n := hΘ' hvU
  refine ⟨?_, fun a => (hR n v hmem (hvβ'.trans h2L) hβL (WithLp.toLp 2 ω, 0)).1 a⟩
  exact centModelU_r_hasFDerivAt hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
    (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0) n v hmem (WithLp.toLp 2 ω, 0)

/-- **`P3PcKSpec` for the centred grid** (`lem:pc-K`, spectrum part, on the near region `|β-β₀| < 1/log(1/h)`): the
folded ratio `f_{u,h}/f_{0,h} ∈ [c, C]` there (`centModel_l2Rep_range`, the folding paragraph of `lem:pc-near`), so
`cΣ₀ ≤ Σ_u ≤ CΣ₀` (`Σ_u = Σ[f_{u,h}1_{C_h}]`, monotone in the weight: `dot_specCov_le`). Any sets `S`. -/
theorem centPcKSpecU (htend : Tendsto h atTop (𝓝 0)) (S : ℕ → Set (P3Vec (p + 2))) :
    P3PcKSpec (centGridU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A)
      (fun n u => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig n u η0)
      (P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 S) := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  intro _
  obtain ⟨c, C, hc, hcC, hr⟩ := centModelU_l2Rep_range_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm 1 zero_le_one
  refine ⟨c, C, hc, ?_⟩
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (2 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu v
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL2 : 2 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨-, hβ⟩ := hu
  have hβL : |centDelta Dd L x₀ h n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) ≤ 1 :=
    ((lt_div_iff₀ hLpos).1 hβ).le
  have hpt : ∀ ω, c * M.toFoldCov.F n 0 η0 ω ≤ M.toFoldCov.F n u η0 ω ∧
      M.toFoldCov.F n u η0 ω ≤ C * M.toFoldCov.F n 0 η0 ω := by
    intro ω
    have hε : |centDelta Dd L x₀ h n (iBeta p) * WithLp.ofLp u (iBeta p)| < cmEps d x₀ / 2 := by
      refine hβ.trans ?_
      rw [div_lt_iff₀ hLpos]
      rw [div_lt_iff₀ he] at hL2
      linarith
    obtain ⟨h1, h2⟩ := hr n (WithLp.ofLp u) hε hβL M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0)
      (fun _ _ => 0) η0 (ω, 0)
    have hF0 : 0 < M.toFoldCov.F n 0 η0 ω := M.F_zero_pos n ω
    have e : 1 + (M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) = M.toFoldCov.F n u η0 ω / M.toFoldCov.F n 0 η0 ω := by
      show 1 + (M.toFoldCov.F n (WithLp.toLp 2 (WithLp.ofLp u)) η0 ω / M.toFoldCov.F n 0 M.toFoldCov.η0 ω - 1) = _
      rw [WithLp.toLp_ofLp, add_sub_cancel]; rfl
    rw [e] at h1 h2
    exact ⟨(le_div_iff₀ hF0).1 h1, (div_le_iff₀ hF0).1 h2⟩
  have hi : ∀ w, Integrable ((GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
      (M.toFoldCov.F n w η0)) := fun w =>
    (integrable_indicator_iff (GaussianLean.TaperGrid.measurableSet_Ch _)).2 (M.toFoldCov.F_int n w η0)
  have hind : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ), (∀ ω, a ω ≤ k * b ω) → ∀ ω,
      (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator a ω ≤
        k * (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator b ω := fun a b k hab ω => by
    by_cases hω : ω ∈ (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hab ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hind' : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ), (∀ ω, k * b ω ≤ a ω) → ∀ ω,
      k * (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator b ω ≤
        (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator a ω := fun a b k hab ω => by
    by_cases hω : ω ∈ (GaussianLean.TaperGrid.Ch (M.toFoldCov.h n) : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hab ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hlo := GaussianLean.dot_specCov_le (M.toFoldCov.x n) ((hi 0).const_mul c) (hi u)
    (hind' _ _ c fun ω => (hpt ω).1) v
  have hhi := GaussianLean.dot_specCov_le (M.toFoldCov.x n) (hi u) ((hi 0).const_mul C)
    (hind _ _ C fun ω => (hpt ω).2) v
  rw [GaussianLean.specCov_const_mul] at hlo hhi
  erw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

end CentU

end MLEJets.Bridge
