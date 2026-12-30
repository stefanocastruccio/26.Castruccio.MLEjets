import MLEJets.Bridge.GridCentRGrad
import MLEJets.Bridge.GridCentNuisLocal_K51d

/-!
# `lem:pc-K` lower bound (`P3PcKLowerFrom`) for the centred model with a general norming `Δ`

Re-run of the `Cent` sections of `GridCentKLower` and `GridCentRGrad` (and of `cgM_pt`, `cgM_fuN_of_mem`,
`cgM_fuN_zero` of `GridCentGlobalGrid`) for `centModel … Δ …` with an arbitrary positive norming `Δ` (instead of
`Δ = centDelta Dd L x₀ h` of the same `L`), the envelope system of `(centEnv, Δ)` as hypothesis `hES`, and an arbitrary
grid structure `G` (the conclusion only uses `G.AssABunif` as a premise). Same proofs.

* `centNear_seg_memG`, `centR_abs_leG`, **`centPcKLowerFromG`**, **`centRGradNearG`**.

Needed for the centred model with nuisance, whose density at `η₀` is normed by `Δ_h(η*)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson MLEJets.PcLower MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section CentG

variable {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (Δ : ℕ → Fin (p + 2) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a)
  (Θ : Set (Jet p))
  (A : P3Atoms (p + 2) r (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.N)

lemma cmG_pt (n : ℕ) (u : P3Vec (p + 2)) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n u =
      ofJet x₀ + WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b) := rfl

/-- On `Θ ⊆ Θ'ₙ`, the density at `u ∈ centU Θ` is `exp L(A_h(ϑᶜ₀ + Δu))`. -/
lemma cmG_fuN_of_mem (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) {n : ℕ}
    {u : P3Vec (p + 2)} (hu : u ∈ centU x₀ Θ h (Δ) n) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN n u =
      fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ +
        WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b))) ξ) := by
  have hmem : (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n u ∈
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hΘ _ hu
    exact ⟨⟨h1, Metric.mem_ball.2 h2⟩, h3⟩
  unfold P3FoldModelN.fuN P3FoldModelN.ptS
  rw [ite_eq_left hmem]
  rfl

lemma cmG_fuN_zero (n : ℕ) :
    (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN n 0 = fun ξ => Real.exp (L x₀ ξ) := by
  unfold P3FoldModelN.fuN
  rw [P3FoldModelN.ptS_zero]
  funext ξ
  show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ξ) = _
  rw [cent_ofJet]



/-- On `P3near(1, centU Θ)` (`Θ ⊆ U ∩ B(ϑ₀,1)`), for small `h`, the whole segment `{tu : t ∈ [0,1]}` has
`ϑ₀ + Δₙtu ∈ Θ'ₙ` and `|Δ_ββtu_β|log(1/h) ≤ 1`. -/
lemma centNear_seg_memG (htend : Tendsto h atTop (𝓝 0)) (hΘ : ∀ x ∈ Θ, x ∈ U ∧ dist x x₀ < 1) :
    ∀ᶠ n in atTop, ∀ u ∈ P3near ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel
        A) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (Δ)) n,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 (t • WithLp.ofLp u)) ∈
        (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n ∧
      |Δ n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| * Real.log (1 / h n) ≤ 1 := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (2 / cmEps d x₀))
  filter_upwards [hLev] with n hn u hu t ht
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL2 : 2 / cmEps d x₀ < Real.log (1 / h n) := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨hvU, hvβ⟩ := hu
  have hvβ' : |Δ n (iBeta p) * u (iBeta p)| < 1 / Real.log (1 / h n) := hvβ
  have h1L : 1 / Real.log (1 / h n) < cmEps d x₀ / 2 := by
    rw [div_lt_iff₀ hLpos]
    rw [div_lt_iff₀ he] at hL2
    linarith
  have ht0 := ht.1; have ht1 := ht.2
  have hβt : |Δ n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| =
      t * |Δ n (iBeta p) * u (iBeta p)| := by
    rw [Pi.smul_apply, smul_eq_mul, show Δ n (iBeta p) * (t * WithLp.ofLp u (iBeta p)) =
      t * (Δ n (iBeta p) * u (iBeta p)) by ring, abs_mul, abs_of_nonneg ht0]
  have hβle : |Δ n (iBeta p) * (t • WithLp.ofLp u) (iBeta p)| ≤
      |Δ n (iBeta p) * u (iBeta p)| := by
    rw [hβt]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
  refine ⟨?_, ?_⟩
  · -- the raw point is `x₀ + t(y - x₀)`, `y = centMap u ∈ Θ`
    obtain ⟨hyU, hyd⟩ := hΘ _ hvU
    have e1 : cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u))) =
        centMap x₀ (h n) (Δ n) ((0 : P3Vec (p + 2)) + t • (u - 0)) := by
      rw [cmG_pt]; unfold centMap; congr 2; ext b; simp
    have e2 : cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u))) =
        x₀ + t • (centMap x₀ (h n) (Δ n) u - x₀) := by
      rw [e1]
      have := centMap_affine x₀ (h n) (Δ n) 0 u t
      rw [centMap_zero] at this
      exact this
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e2]; exact hUc.add_smul_sub_mem hx₀ hyU ht
    · rw [e2, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, ← dist_eq_norm]
      calc t * dist _ x₀ ≤ 1 * dist (centMap x₀ (h n) (Δ n) u) x₀ :=
            mul_le_mul_of_nonneg_right ht1 dist_nonneg
        _ < 1 := by rw [one_mul]; exact hyd
    · show |(jetOf (M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u)))).2.2 - x₀.2.2| < cmEps d x₀ / 2
      rw [centModel_beta_sub]
      exact (hβle.trans_lt hvβ').trans h1L
  · calc _ ≤ |Δ n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) :=
          mul_le_mul_of_nonneg_right hβle hLpos.le
      _ ≤ 1 := ((lt_div_iff₀ hLpos).1 hvβ').le

/-- **`|r_u| ≤ C_bm̄_u`** on `P3near(1, centU Θ)` (`Θ ⊆ U ∩ B(ϑ₀,1)`), every `ω`, for small `h`: the mean value
theorem along `t ↦ tu` with `|∂_ar_{tu}| ≤ C_bΔ_aaM^h_a` (`centModel_ratio_bounds_K`, `K₀ = 1`). -/
theorem centR_abs_leG (htend : Tendsto h atTop (𝓝 0)) (hΘ : ∀ x ∈ Θ, x ∈ U ∧ dist x x₀ < 1) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ᶠ n in atTop,
      ∀ u ∈ P3near ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (Δ)) n, ∀ ω : Fin d → ℝ,
      |p3r h (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN n u ω| ≤
        Cb * envBar (fun a => centEnv γ (h n) a) (fun a => Δ n a) (WithLp.ofLp u)
          (WithLp.toLp 2 ω) := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm with hMdef
  obtain ⟨Cb, hCb, hR⟩ := centModel_ratio_bounds_K hE hF hU hUc hx₀ hLS N η0 (Δ) noise h m hΔ
    hh hh1 hm 1 zero_le_one
  refine ⟨Cb, hCb, ?_⟩
  filter_upwards [centNear_seg_memG hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm Δ hΔ Θ A htend hΘ] with n hn u hu ω
  set g : ℝ → ℝ := fun t => p3r h M.fuN n (WithLp.toLp 2 (t • WithLp.ofLp u)) ω with hg
  set D : ℝ → ℝ := fun t => M.DrN n (t • WithLp.ofLp u) η0 (WithLp.toLp 2 ω, 0) (WithLp.ofLp u)
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (D t) t := by
    intro t ht
    have hFd : HasFDerivAt (fun w : Fin (p + 2) → ℝ => p3r h M.fuN n (WithLp.toLp 2 w) ω)
        (M.DrN n (t • WithLp.ofLp u) η0 (WithLp.toLp 2 ω, 0)) (t • WithLp.ofLp u) :=
      centModel_r_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 (Δ) noise h m hΔ hh hh1 hm
        (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0) n (t • WithLp.ofLp u) (hn u hu t ht).1
        (WithLp.toLp 2 ω, 0)
    have hl : HasDerivAt (fun t : ℝ => t • WithLp.ofLp u) (WithLp.ofLp u) t := by
      simpa using (hasDerivAt_id t).smul_const (WithLp.ofLp u)
    exact hFd.comp_hasDerivAt t hl
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖D t‖ ≤
      Cb * envBar (fun a => centEnv γ (h n) a) (fun a => Δ n a) (WithLp.ofLp u)
        (WithLp.toLp 2 ω) := by
    intro t ht
    obtain ⟨hmem, hβ⟩ := hn u hu t (Set.Ico_subset_Icc_self ht)
    have hb := (hR n (t • WithLp.ofLp u) hmem hβ (WithLp.toLp 2 ω, 0)).1
    have e : D t = ∑ a, WithLp.ofLp u a * M.DrN n (t • WithLp.ofLp u) η0 (WithLp.toLp 2 ω, 0) (Pi.single a 1) := by
      simp only [D, P3FoldModelN.DrN_single]
      simp [P3FoldModelN.DrN, mul_comm]
    rw [e, Real.norm_eq_abs, envBar, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (hb a) (abs_nonneg (WithLp.ofLp u a))
    calc _ ≤ |WithLp.ofLp u a| * (Cb * (Δ n a * centEnv γ (h n) a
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
(`specCov_sub'`), `r_u` even (`f_ϑ` even on `U`), `|r_u| ≤ C_bm̄_u` (`centR_abs_leG`), `|r_u| ≤ C`
(`centModel_l2Rep_range`), the envelope system of `centEnv` (`centEnv_gridEnvSys_of_assF`), the integral hypothesis
read from `P3PcKLowerFrom` (`m̄ = C_s·envBar`, `C_s > 0`), and the `ω`-gradient input `P3RGradNear`; then
`κ = c_D/2`, `∫_{C_h}r_u² = p3RInt`. Hypotheses besides the paper's: `Θ ⊆ U ∩ B(ϑ₀,1)`. -/
theorem centPcKLowerFromG (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) (max 1 ((d : ℝ) / 2)))
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ dist x x₀ < 1) {Cs : ℝ} (hCs : 0 < Cs)
    (G : P3Grid ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel A))
    (hgrad : P3RGradNear h (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN
      (fun n a ω => centEnv γ (h n) a ω) (Δ)
      (P3near ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (Δ)))) :
    P3PcKLowerFrom G h
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN
      (fun n u => (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.Sig n u η0)
      (p3mbar ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel A).Δ
        (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (Δ))) := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm with hMdef
  set Un := P3near (M.toFoldCov.toCovData.toModel A) (iBeta p) (fun n => Real.log (1 / h n)) 1
    (centU x₀ Θ h (Δ)) with hUn
  intro _ hball0
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨CF, c₀, C₀, hFG⟩ := assEF_gridHyp (d := d) hE hF
  obtain ⟨CF', Cg, hFf⟩ := assEF_p3PcFactsHyp (d := d) hE hF
  have hD0 : volume Dd ≠ 0 := by
    rw [← volume_closure_eq_of_frontier hDf]; intro h0; rw [h0] at hDd0; simp at hDd0
  set Fh : ℝ → E → ℝ := fun h' => foldE h' fun ω => Real.exp (L x₀ ω) with hFh
  have hEven : ∀ η : Fin d → ℝ, Real.exp (L x₀ (-η)) = Real.exp (L x₀ η) := hE.even x₀ hx₀
  -- the symbols `s = r_u` on `E`
  set s : ℕ → P3Vec (p + 2) → E → ℝ := fun n u ω => p3r h M.fuN n u (WithLp.ofLp ω) with hs
  have hfu0 : ∀ n, M.fuN n 0 = fun ξ => Real.exp (L x₀ ξ) := fun n =>
    cmG_fuN_zero hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm Δ hΔ n
  have hF0pos : ∀ n (ω : E), 0 < Fh (h n) ω := fun n ω => by
    have := M.F_zero_pos n ω
    rwa [centModel_F_zero] at this
  have hSig0 : ∀ n, M.toFoldCov.toCovData.Sig n 0 η0 =
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))) := fun n =>
    M.toFoldCov.toCovData_hSig (Fh := Fh)
      (fun n => centModel_F_zero hE hF hU hUc hx₀ hLS N η0 (Δ) noise h m hΔ hh hh1 hm n _) n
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
      rwa [centModel_F_zero] at this
    rw [e1, specCov_sub' _ ((integrable_indicator_iff hS).2 (M.toFoldCov.F_int n u η0)) hi0, ← hSig0 n]
    rfl
  -- `|r_u| ≤ C_bm̄_u`, `|r_u| ≤ C`, the gradient input
  obtain ⟨Cb, hCb, hrb⟩ := centR_abs_leG hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm Δ hΔ Θ A htend hΘ
  obtain ⟨Kg, hKg, s', hgr⟩ := hgrad
  obtain ⟨c1, C1, hc1, -, hr1⟩ := centModel_l2Rep_range hE hF hU hUc hx₀ hLS N η0 (Δ) noise h m
    hΔ hh hh1 hm
  set K := max Cb Kg with hKdef
  have hK : 0 ≤ K := le_max_of_le_left hCb
  have hLev := (tendsto_log_inv_atTop hh htend).eventually_gt_atTop 0
  have hsinf : ∀ᶠ n in atTop, ∀ u ∈ Un n, ∀ ω, |s n u ω| ≤ |C1| + |c1| + 1 := by
    filter_upwards [hLev] with n hLpos u hu ω
    obtain ⟨-, hβ⟩ := hu
    have hβL : |Δ n (iBeta p) * WithLp.ofLp u (iBeta p)| * Real.log (1 / h n) ≤ 1 :=
      ((lt_div_iff₀ hLpos).1 hβ).le
    obtain ⟨h1, h2⟩ := hr1 n (WithLp.ofLp u) hβL M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0)
      (fun _ _ => 0) η0 (ω, 0)
    have e : 1 + (M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) (fun _ _ _ => 0) (fun _ _ => 0)).r n
        (WithLp.ofLp u) η0 (ω, 0) = 1 + s n u ω := by
      show 1 + (M.toFoldCov.F n (WithLp.toLp 2 (WithLp.ofLp u)) η0 ω / M.toFoldCov.F n 0 M.toFoldCov.η0 ω - 1) = _
      rw [WithLp.toLp_ofLp]; rfl
    rw [e] at h1 h2
    rw [abs_le]
    constructor <;> cases abs_cases C1 <;> cases abs_cases c1 <;> linarith
  have hlow := p3PcKLower_grid (N := M.toFoldCov.toCovData.N) (Sig := fun n u => M.toFoldCov.toCovData.Sig n u η0)
    (U := Un) (Me := fun n a ω => centEnv γ (h n) a ω) (Δ := Δ) (s := s)
    Fh hFG hFf.grad (fun h' ω => foldE_neg_of_even hEven ω) m hm hDm hDd hD0 hDf
    (fun n k hk => (hgrid n k).1 hk) hh htend hSig0 hSigu (fun n a => (hΔ n a).le)
    (fun n a ω => centEnv_nonneg _ a ω) (fun n a => continuous_centEnv (hh n) a) hK
    (Eventually.of_forall fun n u _ => by
      have h1 := measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n u)) (h n)
      have h2 := measurable_foldSum (M.fθ_meas n _ (M.ptS_mem n 0)) (h n)
      exact ((h1.div h2).sub_const 1).comp (WithLp.measurable_ofLp _ _))
    (Eventually.of_forall fun n u _ ω => by
      have hev : ∀ v : P3Vec (p + 2), ∀ η, M.fuN n v (-η) = M.fuN n v η := fun v η =>
        hE.even (cent x₀.2.2 (h n) (M.ptS n v)) (M.ptS_mem n v).1.1 η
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
    hES
  case hball =>
    intro A'
    obtain ⟨CA, hCA⟩ := hball0 (max A' 0) (le_max_right _ _)
    refine ⟨(1 + (Cs⁻¹) ^ 2) * max CA 0, ?_⟩
    filter_upwards [hCA, hsinf, hLev] with n hn hsn hLpos u hu
    set eb : (Fin d → ℝ) → ℝ := fun x => envBar (fun a => centEnv γ (h n) a) (fun a => Δ n a)
      (WithLp.ofLp u) (WithLp.toLp 2 x) with heb
    have hebc : Continuous eb := (continuous_envBar (fun a => continuous_centEnv (hh n) a) _ _).comp
      (PiLp.continuous_toLp 2 _)
    have hmbar : ∀ x, p3mbar (M.toFoldCov.toCovData.toModel A).Δ (fun n a ω => centEnv γ (h n) a ω) Cs n u x =
        Cs * eb x := fun x => by
      simp only [heb, p3mbar, envBar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      show |u a| * (Cs * (Δ n a * centEnv γ (h n) a x)) = _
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
          (fun a => Δ n a) (WithLp.ofLp u) ω ^ 2)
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




/-- **`P3RGradNear` for the centred grid** on `P3near(1, centU Θ)` (`lem:pc-K`, the `ω`-gradient of
`r_u = f_{u,h}/f_{0,h} - 1`): `centRatio_grad` with `w = Δₙu`, read on `E` through `ofLp`
(`|w_a| = Δ_aa|u_a|`, so `∑_a|w_a|M^h_a = m̄_u`). Hypotheses: `ass:K`(i) (`centAssKi`) and the clipping domain
`Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` of `centModel`. -/
theorem centRGradNearG (hK : centAssKi L U γ) (htend : Tendsto h atTop (𝓝 0))
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    P3RGradNear h (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN
      (fun n a ω => centEnv γ (h n) a ω) (Δ)
      (P3near ((centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (Δ))) := by
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm with hMdef
  obtain ⟨K, hK0, hcore⟩ := centRatio_grad hE hF hU hUc hx₀ hLS hK
  refine ⟨K, hK0, fun n u y => fderiv ℝ (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) y, ?_⟩
  filter_upwards [centNear_seg_memG hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm Δ hΔ Θ A htend
    (fun x hx => (hΘ x hx).1)] with n hn u hu y _
  set w : P3Vec (p + 2) := WithLp.toLp 2 (fun b => Δ n b * WithLp.ofLp u b) with hw
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ofJet x₀ + t • w ∈ cmTheta d x₀ U (h n) ∧
      |(jetOf (ofJet x₀ + t • w)).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hn u hu t ht
    have ept : M.pt n (WithLp.toLp 2 (t • WithLp.ofLp u)) = ofJet x₀ + t • w := by
      rw [cmG_pt]; ext b; simp [w]; ring
    have eβ := centModel_beta_sub hE hF hU hUc hx₀ hLS N η0 (Δ) noise h m hΔ hh hh1 hm n
      (t • WithLp.ofLp u)
    rw [ept] at h1 eβ
    exact ⟨h1, by rw [eβ]; exact h2⟩
  obtain ⟨S, hS, hSb⟩ := hcore (h n) (hh n) (hh1 n) w hseg (WithLp.ofLp y)
  have hfu : M.fuN n u = fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ + w)) ξ) :=
    cmG_fuN_of_mem hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm Δ hΔ Θ hΘ hu.1
  have hfu0 := cmG_fuN_zero hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm Δ hΔ n
  have hfun : (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) =
      (fun ω => foldSum (h n) (fun ξ => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀ + w)) ξ)) ω /
        foldSum (h n) (fun ξ => Real.exp (L x₀ ξ)) ω - 1) ∘ WithLp.ofLp := by
    funext ω; simp only [p3r, Function.comp, hfu]; rw [hfu0]
  have hD' : HasFDerivAt (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) (S.comp ofLpCLM) y := by
    rw [hfun]; exact hS.comp y ofLpCLM.hasFDerivAt
  have he : fderiv ℝ (fun ω : E => p3r h M.fuN n u (WithLp.ofLp ω)) y = S.comp ofLpCLM := hD'.fderiv
  refine ⟨(he ▸ hD').hasFDerivWithinAt, ?_⟩
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) norm_ofLpCLM_le).trans (hSb.trans (le_of_eq ?_)))
  have hsum : ∑ a, |w a| * centEnv γ (h n) a (WithLp.ofLp y) =
      PcLower.envBar (fun a => centEnv γ (h n) a) (fun a => Δ n a) (WithLp.ofLp u) y := by
    unfold PcLower.envBar
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w, PiLp.toLp_apply, abs_mul, abs_of_pos (hΔ n a)]
    ring
  rw [hsum]; ring


end CentG

end MLEJets.Bridge
