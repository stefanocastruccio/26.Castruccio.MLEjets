import MLEJets.Bridge.P3CentModelUDTriple
import MLEJets.Bridge.GridCentKLower

/-!
# `lem:pc-K` (lower bound) for the unclipped centred grid

Paper: `supp/part3.tex`, `lem:pc-K`, `lem:pc-near`.

Re-run on `cgMU` of `GridCentKLower.lean`: `centNear_seg_memU` (the segment `[0,u]` of `P3near(1, centU Θ)` stays in
`A_h⁻¹U`, by convexity of `U`; `Θ ⊆ U` only), `centR_abs_leU`, `centPcKLowerFromU`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid
open GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section CentU

variable {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)
  (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)

/-- On `P3near(1, centU Θ)` (`Θ ⊆ U ∩ B(ϑ₀,1)`), for small `h`, the whole segment `{tu : t ∈ [0,1]}` has
`ϑ₀ + Δₙtu ∈ Θ'ₙ` and `|Δ_ββtu_β|log(1/h) ≤ 1`. -/
lemma centNear_seg_memU (hUc : Convex ℝ U) (htend : Tendsto h atTop (𝓝 0)) (hΘ : Θ ⊆ U) :
    ∀ᶠ n in atTop, ∀ u ∈ P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        A) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd L x₀ h)) n,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n (WithLp.toLp 2 (t • WithLp.ofLp u)) ∈
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| < cmEps d x₀ / 2 ∧
      |centDelta Dd L x₀ h n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| * Real.log (1 / h n) ≤ 1 := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (2 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu t ht
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL2 : 2 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨hvU, hvβ⟩ := hu
  have hvβ' : |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < 1 / Real.log (1 / h n) := hvβ
  have h1L : 1 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL2
    linarith
  have ht0 := ht.1; have ht1 := ht.2
  have hβt : |centDelta Dd L x₀ h n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| =
      t * |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| := by
    rw [Pi.smul_apply, smul_eq_mul, show centDelta Dd L x₀ h n (iBeta p) * (t * WithLp.ofLp u (iBeta p)) =
      t * (centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)) by ring, abs_mul, abs_of_nonneg ht0]
  have hβle : |centDelta Dd L x₀ h n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| ≤
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| := by
    rw [hβt]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
  refine ⟨?_, (hβle.trans_lt hvβ').trans h1L, ?_⟩
  · -- the raw point is `x₀ + t(y - x₀)`, `y = centMap u ∈ Θ`
    have hyU := hΘ hvU
    have e1 : cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u))) =
        centMap x₀ (h n) (centDelta Dd L x₀ h n) ((0 : P3Vec (p + 2)) + t • (u - 0)) := by
      rw [cgMU_pt]; unfold centMap; congr 2; ext b; simp
    have e2 : cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u))) =
        x₀ + t • (centMap x₀ (h n) (centDelta Dd L x₀ h n) u - x₀) := by
      rw [e1]
      have := centMap_affine x₀ (h n) (centDelta Dd L x₀ h n) 0 u t
      rw [centMap_zero] at this
      exact this
    show cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u))) ∈ U
    rw [e2]; exact hUc.add_smul_sub_mem hx₀ hyU ht
  · calc _ ≤ |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) :=
          mul_le_mul_of_nonneg_right hβle hLpos.le
      _ ≤ 1 := ((lt_div_iff₀ hLpos).1 hvβ').le

/-- **`|r_u| ≤ C_bm̄_u`** on `P3near(1, centU Θ)` (`Θ ⊆ U ∩ B(ϑ₀,1)`), every `ω`, for small `h`: the mean value
theorem along `t ↦ tu` with `|∂_ar_{tu}| ≤ C_bΔ_aaM^h_a` (`centModel_ratio_bounds_K`, `K₀ = 1`). -/
theorem centR_abs_leU (hUc : Convex ℝ U) (htend : Tendsto h atTop (𝓝 0)) (hΘ : Θ ⊆ U) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ᶠ n in atTop,
      ∀ u ∈ P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd L x₀ h)) n, ∀ ω : Fin d → ℝ,
      |p3r h (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN n u ω| ≤
        Cb * envBar (fun a => centEnv γ (h n) a) (fun a => centDelta Dd L x₀ h n a) (WithLp.ofLp u)
          (WithLp.toLp 2 ω) := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  obtain ⟨Cb, hCb, hR⟩ := centModelU_ratio_bounds_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 1 zero_le_one
  refine ⟨Cb, hCb, ?_⟩
  filter_upwards [centNear_seg_memU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A hUc htend hΘ] with n hn u hu ω
  set g : ℝ → ℝ := fun t => p3r h M.fuN n (WithLp.toLp 2 (t • WithLp.ofLp u)) ω with hg
  set D : ℝ → ℝ := fun t => M.DrN n (t • WithLp.ofLp u) η0 (WithLp.toLp 2 ω, 0) (WithLp.ofLp u)
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (D t) t := by
    intro t ht
    have hFd : HasFDerivAt (fun w : Fin (p + 2) → ℝ => p3r h M.fuN n (WithLp.toLp 2 w) ω)
        (M.DrN n (t • WithLp.ofLp u) η0 (WithLp.toLp 2 ω, 0)) (t • WithLp.ofLp u) :=
      centModelU_r_hasFDerivAt hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
        (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0) n (t • WithLp.ofLp u) (hn u hu t ht).1
        (WithLp.toLp 2 ω, 0)
    have hl : HasDerivAt (fun t : ℝ => t • WithLp.ofLp u) (WithLp.ofLp u) t := by
      simpa using (hasDerivAt_id t).smul_const (WithLp.ofLp u)
    exact hFd.comp_hasDerivAt t hl
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖D t‖ ≤
      Cb * envBar (fun a => centEnv γ (h n) a) (fun a => centDelta Dd L x₀ h n a) (WithLp.ofLp u)
        (WithLp.toLp 2 ω) := by
    intro t ht
    obtain ⟨hmem, hcl, hβ⟩ := hn u hu t (Set.Ico_subset_Icc_self ht)
    have hb := (hR n (t • WithLp.ofLp u) hmem hcl hβ (WithLp.toLp 2 ω, 0)).1
    have e : D t = ∑ a, WithLp.ofLp u a * M.DrN n (t • WithLp.ofLp u) η0 (WithLp.toLp 2 ω, 0) (Pi.single a 1) := by
      simp only [D, P3FoldModelN.DrN_single]
      simp [P3FoldModelN.DrN, mul_comm]
    rw [e, Real.norm_eq_abs, envBar, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (hb a) (abs_nonneg (WithLp.ofLp u a))
    calc _ ≤ |WithLp.ofLp u a| * (Cb * (centDelta Dd L x₀ h n a * centEnv γ (h n) a
          (WithLp.ofLp (WithLp.toLp 2 ω, (0 : Fin 2)).1))) := this
      _ = _ := by simp only [WithLp.ofLp_toLp]; ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun t ht => (hder t ht).hasDerivWithinAt) hbd
  have hg1 : g 1 = p3r h M.fuN n u ω := by simp only [hg, one_smul, WithLp.toLp_ofLp]
  have hg0 : g 0 = 0 := by
    have hpos : 0 < foldSum (h n) (M.fuN n 0) ω := M.F_zero_pos n (WithLp.toLp 2 ω)
    simp only [hg, zero_smul]
    show foldSum (h n) (M.fuN n (WithLp.toLp 2 0)) ω / foldSum (h n) (M.fuN n 0) ω - 1 = 0
    rw [show (WithLp.toLp 2 (0 : Fin (p + 2) → ℝ) : P3Vec (p + 2)) = 0 from rfl, div_self hpos.ne', sub_self]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt

set_option maxHeartbeats 1600000 in
/-- **`P3PcKLowerFrom` for the centred grid** on `P3near(1, centU Θ)` (`lem:pc-K`, lower bound): `p3PcKLower_grid`
with `F_h = (f_{ϑ₀})_h` (`assEF_gridHyp`, `assEF_p3PcFactsHyp`), `s = r_u`, `Σ_u - Σ₀ = Σ[r_uF_h1_{C_h}]`
(`specCov_sub'`), `r_u` even (`f_ϑ` even on `U`), `|r_u| ≤ C_bm̄_u` (`centR_abs_le`), `|r_u| ≤ C`
(`centModel_l2Rep_range`), the envelope system of `centEnv` (`centEnv_gridEnvSys_of_assF`), the integral hypothesis
read from `P3PcKLowerFrom` (`m̄ = C_s·envBar`, `C_s > 0`), and the `ω`-gradient input `P3RGradNear`; then
`κ = c_D/2`, `∫_{C_h}r_u² = p3RInt`. Hypotheses besides the paper's: `Θ ⊆ U ∩ B(ϑ₀,1)`. -/
theorem centPcKLowerFromU (hUc : Convex ℝ U) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (hΘ : Θ ⊆ U) {Cs : ℝ} (hCs : 0 < Cs)
    (hgrad : P3RGradNear h (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN
      (fun n a ω => centEnv γ (h n) a ω) (centDelta Dd L x₀ h)
      (P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd L x₀ h)))) :
    P3PcKLowerFrom (centGridU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A) h
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).fuN
      (fun n u => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.Sig n u η0)
      (p3mbar ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A).Δ
        (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd L x₀ h))) := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  set Un := P3near (M.toFoldCov.toCovData.toModel A) (iBeta p) (fun n => Real.log (1 / h n)) 1
    (centU x₀ Θ h (centDelta Dd L x₀ h)) with hUn
  intro _ hball0
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨CF, c₀, C₀, hFG⟩ := assEF_gridHyp (d := d) hE hF
  obtain ⟨CF', Cg, hFf⟩ := assEF_p3PcFactsHyp (d := d) hE hF
  obtain ⟨CG, hCG⟩ := hG
  have hD0 : volume Dd ≠ 0 := by
    rw [← volume_closure_eq_of_frontier hDf]; intro h0; rw [h0] at hDd0; simp at hDd0
  set Fh : ℝ → E → ℝ := fun h' => foldE h' fun ω => Real.exp (L x₀ ω) with hFh
  have hEven : ∀ η : Fin d → ℝ, Real.exp (L x₀ (-η)) = Real.exp (L x₀ η) := hE.even x₀ hx₀
  -- the symbols `s = r_u` on `E`
  set s : ℕ → P3Vec (p + 2) → E → ℝ := fun n u ω => p3r h M.fuN n u (WithLp.ofLp ω) with hs
  have hfu0 : ∀ n, M.fuN n 0 = fun ξ => Real.exp (L x₀ ξ) := fun n =>
    cgMU_fuN_zero hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ n
  have hF0pos : ∀ n (ω : E), 0 < Fh (h n) ω := fun n ω => by
    have := M.F_zero_pos n ω
    rwa [centModelU_F_zero] at this
  have hSig0 : ∀ n, M.toFoldCov.toCovData.Sig n 0 η0 =
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))) := fun n =>
    M.toFoldCov.toCovData_hSig (Fh := Fh)
      (fun n => centModelU_F_zero hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n _) n
  have hSigu : ∀ᶠ n in atTop, ∀ u ∈ Un n, M.toFoldCov.toCovData.Sig n u η0 - M.toFoldCov.toCovData.Sig n 0 η0 =
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω)) := by
    refine Eventually.of_forall fun n u _ => ?_
    have hS := measurableSet_Ch (d := d) (h n)
    have e1 : (Ch (h n) : Set E).indicator (fun ω => s n u ω * Fh (h n) ω) =
        fun ω => (Ch (h n) : Set E).indicator (M.toFoldCov.F n u η0) ω -
          (Ch (h n) : Set E).indicator (Fh (h n)) ω := by
      funext ω
      by_cases hω : ω ∈ (Ch (h n) : Set E)
      · simp only [Set.indicator_of_mem hω]
        have hp := hF0pos n ω
        show (foldSum (h n) (M.fuN n u) (WithLp.ofLp ω) / foldSum (h n) (M.fuN n 0) (WithLp.ofLp ω) - 1) *
            Fh (h n) ω = foldSum (h n) (M.fuN n u) (WithLp.ofLp ω) - Fh (h n) ω
        rw [hfu0 n]
        show (foldSum (h n) (M.fuN n u) (WithLp.ofLp ω) / Fh (h n) ω - 1) * Fh (h n) ω = _
        field_simp
      · simp [Set.indicator_of_notMem hω]
    have hi0 : Integrable ((Ch (h n) : Set E).indicator (Fh (h n))) := by
      have := (integrable_indicator_iff hS).2 (M.toFoldCov.F_int n 0 η0)
      rwa [centModelU_F_zero] at this
    rw [e1, specCov_sub' _ ((integrable_indicator_iff hS).2 (M.toFoldCov.F_int n u η0)) hi0, ← hSig0 n]
    rfl
  -- `|r_u| ≤ C_bm̄_u`, `|r_u| ≤ C`, the gradient input
  obtain ⟨Cb, hCb, hrb⟩ := centR_abs_leU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Θ A hUc htend hΘ
  obtain ⟨Kg, hKg, s', hgr⟩ := hgrad
  obtain ⟨c1, C1, hc1, -, hr1⟩ := centModelU_l2Rep_range_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm 1 zero_le_one
  set K := max Cb Kg with hKdef
  have hK : 0 ≤ K := le_max_of_le_left hCb
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop 0
  have hsinf : ∀ᶠ n in atTop, ∀ u ∈ Un n, ∀ ω, |s n u ω| ≤ |C1| + |c1| + 1 := by
    filter_upwards [hLev, centClip_ev hE hh htend] with n hLpos hcl u hu ω
    obtain ⟨-, hβ⟩ := hu
    have hβL : |centDelta Dd L x₀ h n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) ≤ 1 :=
      ((lt_div_iff₀ hLpos).1 hβ).le
    obtain ⟨h1, h2⟩ := hr1 n (WithLp.ofLp u) (hcl _ (by linarith)) hβL M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0)
      (fun _ _ => 0) η0 (ω, 0)
    have e : 1 + (M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) = 1 + s n u ω := by
      show 1 + (M.toFoldCov.F n (WithLp.toLp 2 (WithLp.ofLp u)) η0 ω / M.toFoldCov.F n 0 M.toFoldCov.η0 ω - 1) = _
      rw [WithLp.toLp_ofLp]; rfl
    rw [e] at h1 h2
    rw [abs_le]
    constructor <;> cases abs_cases C1 <;> cases abs_cases c1 <;> linarith
  have hlow := p3PcKLower_grid (N := M.toFoldCov.toCovData.N) (Sig := fun n u => M.toFoldCov.toCovData.Sig n u η0)
    (U := Un) (Me := fun n a ω => centEnv γ (h n) a ω) (Δ := centDelta Dd L x₀ h) (s := s)
    Fh hFG hFf.grad (fun h' ω => foldE_neg_of_even hEven ω) m hm hDm hDd hD0 hDf
    (fun n k hk => (hgrid n k).1 hk) hh htend hSig0 hSigu (fun n a => (hΔ n a).le)
    (fun n a ω => centEnv_nonneg _ a ω) (fun n a => continuous_centEnv (hh n) a) hK
    (Eventually.of_forall fun n u _ => by
      have h1 := measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n u)) (h n)
      have h2 := measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n 0)) (h n)
      exact ((h1.div h2).sub_const 1).comp (WithLp.measurable_ofLp _ _))
    (Eventually.of_forall fun n u _ ω => by
      have hev : ∀ v : P3Vec (p + 2), ∀ η, M.fuN n v (-η) = M.fuN n v η := fun v η =>
        hE.even (cent x₀.2.2 (h n) (M.ptS n v)) (M.ptS_mem n v) η
      show foldE (h n) (M.fuN n u) (-ω) / foldE (h n) (M.fuN n 0) (-ω) - 1 =
        foldE (h n) (M.fuN n u) ω / foldE (h n) (M.fuN n 0) ω - 1
      rw [foldE_neg_of_even (hev u), foldE_neg_of_even (hev 0)])
    (by
      filter_upwards [hrb] with n hn u hu ω
      have := hn u hu (WithLp.ofLp ω)
      rw [WithLp.toLp_ofLp] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (envBar_nonneg (fun a x => centEnv_nonneg _ a x) (fun a => (hΔ n a).le) _ _)))
    hsinf s'
    (by filter_upwards [hgr] with n hn u hu y hy; exact (hn u hu y hy).1)
    (by
      filter_upwards [hgr] with n hn u hu y hy
      refine (hn u hu y hy).2.trans ?_
      have h0 := envBar_nonneg (fun a x => centEnv_nonneg (γ := γ) (d := d) (h n) a x) (fun a => (hΔ n a).le)
        (WithLp.ofLp u) y
      have h1 := mEnv_nonneg (h n) 1 (WithLp.ofLp y)
      gcongr
      exact le_max_right _ _)
    ?hball (A := max 1 ((d : ℝ) / 2)) (le_max_of_le_left zero_le_one)
    (centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG)
  case hball =>
    intro A'
    obtain ⟨CA, hCA⟩ := hball0 (max A' 0) (le_max_right _ _)
    refine ⟨(1 + (Cs⁻¹) ^ 2) * max CA 0, ?_⟩
    filter_upwards [hCA, hsinf, hLev] with n hn hsn hLpos u hu
    set eb : (Fin d → ℝ) → ℝ := fun x => envBar (fun a => centEnv γ (h n) a) (fun a => centDelta Dd L x₀ h n a)
      (WithLp.ofLp u) (WithLp.toLp 2 x) with heb
    have hebc : Continuous eb := (continuous_envBar (fun a => continuous_centEnv (hh n) a) _ _).comp
      (PiLp.continuous_toLp 2 _)
    have hmbar : ∀ x, p3mbar (M.toFoldCov.toCovData.toModel A).Δ (fun n a ω => centEnv γ (h n) a ω) Cs n u x =
        Cs * eb x := fun x => by
      simp only [heb, p3mbar, envBar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      show |u a| * (Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a x)) = _
      ring
    have hsm : Measurable (fun x => p3r h M.fuN n u x) := by
      have h1 := measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n u)) (h n)
      have h2 := measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n 0)) (h n)
      exact (h1.div h2).sub_const 1
    have hsB : ∀ x, |p3r h M.fuN n u x| ≤ |C1| + |c1| + 1 := fun x => hsn u hu (WithLp.toLp 2 x)
    have hT : gridCube (d := d) (h n) 0 ∩ Metric.closedBall 0 (max A' 0) ⊆ Metric.closedBall 0 (max A' 0) :=
      Set.inter_subset_right
    have hi1 := integrableOn_sq_add_sq hsm hsB hebc hT 1
    have hi2 := integrableOn_sq_add_sq hsm hsB hebc hT Cs
    have hle := setIntegral_Ch_ball_le (hh n) (le_max_left A' 0)
      (g1 := fun x => p3r h M.fuN n u x ^ 2 + (1 * eb x) ^ 2)
      (g2 := fun x => p3r h M.fuN n u x ^ 2 + (Cs * eb x) ^ 2) (k := 1 + (Cs⁻¹) ^ 2)
      (fun x => by positivity)
      (fun x => by
        have hc : (1 * eb x) ^ 2 = (Cs⁻¹) ^ 2 * (Cs * eb x) ^ 2 := by field_simp
        rw [hc]
        nlinarith [sq_nonneg (p3r h M.fuN n u x), sq_nonneg (Cs * eb x), sq_nonneg (Cs⁻¹)]) hi1 hi2
    have hint : ∫ x in gridCube (d := d) (h n) 0 ∩ Metric.closedBall 0 (max A' 0),
        (p3r h M.fuN n u x ^ 2 + (Cs * eb x) ^ 2) ≤ max CA 0 := by
      refine le_trans (le_of_eq ?_) ((hn u hu).trans (le_max_left _ _))
      congr 1; funext x; congr 2; exact (hmbar x).symm
    calc ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A', (s n u ω ^ 2 + envBar (fun a => centEnv γ (h n) a)
          (fun a => centDelta Dd L x₀ h n a) (WithLp.ofLp u) ω ^ 2)
        = ∫ ω in (Ch (h n) : Set E) ∩ Metric.ball 0 A', (fun x => p3r h M.fuN n u x ^ 2 + (1 * eb x) ^ 2)
            (WithLp.ofLp ω) := by
          refine setIntegral_congr_fun ((measurableSet_Ch _).inter Metric.isOpen_ball.measurableSet)
            fun ω _ => ?_
          simp only [hs, heb, one_mul, WithLp.toLp_ofLp]
      _ ≤ _ := hle
      _ ≤ (1 + (Cs⁻¹) ^ 2) * max CA 0 := mul_le_mul_of_nonneg_left hint (by positivity)
  -- `κ = c_D/2`
  intro _
  refine ⟨cD / 2, by positivity, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hlow (min (1 / 2) (cD / 2 * ε)) (lt_min (by norm_num) (by positivity))
  refine ⟨C / (cD / 2), ?_⟩
  filter_upwards [hC] with n hn u hu
  have h1 := hn u hu
  have hW : ∫ ω in (Ch (h n) : Set E), s n u ω ^ 2 = p3RInt h M.fuN n u := by
    rw [Ch_eq_preimage (hh n), p3RInt]
    exact setIntegral_ofLp (gridCube (d := d) (h n) 0) (fun y => (p3r h M.fuN n u y) ^ 2)
  rw [hW, ← hcDdef] at h1
  have hW0 : 0 ≤ p3RInt h M.fuN n u := integral_nonneg fun _ => sq_nonneg _
  have hm1 : min (1 / 2) (cD / 2 * ε) ≤ 1 / 2 := min_le_left _ _
  have hm2 : min (1 / 2) (cD / 2 * ε) ≤ cD / 2 * ε := min_le_right _ _
  have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have a1 : cD / 2 * p3RInt h M.fuN n u ≤ (1 - min (1 / 2) (cD / 2 * ε)) * cD * p3RInt h M.fuN n u := by
    have : cD / 2 ≤ (1 - min (1 / 2) (cD / 2 * ε)) * cD := by nlinarith
    exact mul_le_mul_of_nonneg_right this hW0
  have a2 : min (1 / 2) (cD / 2 * ε) * ‖u‖ ^ 2 ≤ cD / 2 * ε * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hm2 hu0
  have a3 : cD / 2 * (C / (cD / 2)) = C := by field_simp
  have : cD / 2 * (p3RInt h M.fuN n u - ε * ‖u‖ ^ 2 - C / (cD / 2)) =
      cD / 2 * p3RInt h M.fuN n u - cD / 2 * ε * ‖u‖ ^ 2 - C := by
    rw [mul_sub, mul_sub, a3]; ring
  rw [this]
  have key : cD / 2 * p3RInt h M.fuN n u - cD / 2 * ε * ‖u‖ ^ 2 - C ≤
      (1 - min (1 / 2) (cD / 2 * ε)) * cD * p3RInt h M.fuN n u - min (1 / 2) (cD / 2 * ε) * ‖u‖ ^ 2 - C := by
    linarith
  exact key.trans h1

end CentU

end MLEJets.Bridge
