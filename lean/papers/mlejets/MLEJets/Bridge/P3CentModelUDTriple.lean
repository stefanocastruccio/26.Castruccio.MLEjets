import MLEJets.Bridge.P3CentModelUGlobal
import MLEJets.Bridge.GridCentDTriple

/-!
# `thm:lk-main`(d) inputs for the unclipped centred grid

Paper: `supp/part3.tex`, `thm:lk-main`(d), `lem:pc-local`.

Re-run on `cgMU` of `GridCentDTriple.lean`: `cgRU`, `cgAU` (representation and atoms of `centHypGlobalVerifU`),
`cgMU_repMatchesL2`, `cgMU_allMatchesL2`, `cgMU_regMatchesL2`, `cgMU_lk_d`. The `β`-clip `|Δ_ββu_β| < ε₀/2` needed by
the ratio bounds of `centModelU` holds eventually on the region `|Δ_ββu_β|log(1/h) ≤ 2` of `centNuisAtomsU`
(`centClip_ev`, from `h → 0`); hence `cgRU_bddOn`, `cgRU_HC1on` and the two `Matches` lemmas take `h → 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- Eventually (`h → 0`), `|t|log(1/h) ≤ 2` forces the `β`-clip `|t| < ε₀/2`. -/
lemma centClip_ev {p : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} (hE : AssE L x₀ U)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| * Real.log (1 / h n) ≤ 2 → |t| < cmEps d x₀ / 2 := by
  have he : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  filter_upwards [(tendsto_log_inv_atTop hh htend).eventually_gt_atTop (max 0 (8 / cmEps d x₀))] with n hn t ht
  have hLpos : 0 < Real.log (1 / h n) := lt_of_le_of_lt (le_max_left _ _) hn
  have hL8 : 8 < cmEps d x₀ * Real.log (1 / h n) := by
    have := lt_of_le_of_lt (le_max_right _ _) hn
    rw [div_lt_iff₀ he] at this; linarith
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_right hc hLpos.le
  linarith

section CentU

variable {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- **`P3RepMatchesL2` for the centred grid** with the atoms and representation of `centHypGlobalVerif`. -/
theorem cgMU_repMatchesL2 (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
        (nobs : ℕ → ℝ),
      let M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let A := ((centNuisAtomsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A0).withL2Spec R).withL2Local R d
        M.toFoldCov.toCovData.SigU
      P3RepMatchesL2 (M.toFoldCov.toCovData.toModel A) nobs M.toFoldCov.toCovData.toCovData R M.sqrtW := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨Cb, hCb, hLoc⟩ := centModelU_localM_Cs hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1
    hm hDd hDd0 hgrid (centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG)
  refine ⟨Cb, hCb, fun Cs hCs A0 nobs => ?_⟩
  intro M R A
  have hL : R.LocalM := hLoc Cs hCs _
  exact
    { whitens := P3FoldCov.l2Rep_whitens
      η₀_eq := rfl
      η₀_M := rfl
      deriv := M.toFoldCov.toCovData.toCovData_isDeriv
      sigD_le := fun _ _ _ _ => le_rfl
      hf4 := fun _ => hL.2.1 }


/-- The `L²` representation of `centHypGlobalVerif` (envelopes `C_sΔ_aaM^h_a`, radius `|ω|_∞`). -/
abbrev cgRU (Cs : ℝ) := (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).l2Rep
  (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).DrN
  ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).D2rN (centD2N L x₀ h))
  (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
  (fun _ x => ‖WithLp.ofLp x.1‖)

/-- The atoms of `centHypGlobalVerif`. -/
abbrev cgAU (Cs : ℝ)
    (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :=
  ((centNuisAtomsU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ A0).withL2Spec
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs)).withL2Local
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs) d
    (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.SigU

lemma cgRU_r_meas (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) :
    Measurable ((cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).r n u η) := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  have h1 := P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n (WithLp.toLp 2 u))) (M.h n)
  have h0 := P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n 0)) (M.h n)
  exact ((h1.comp measurable_fst).div (h0.comp measurable_fst)).sub_const 1

lemma cgRU_Dr_meas (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (v : Fin (p + 2) → ℝ) :
    Measurable (fun x => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).DrN n u η x v) := by
  rw [show (fun x => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).DrN n u η x v) = fun x =>
      ∑ a, v a * (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).DrN n u η x (Pi.single a 1) from
    funext fun x => P3FoldModelN.DrN_apply_eq_sum _ n u η x v]
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul
    (centModelU_DrN_measurable hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n u a)

/-- **`BddOn`** on the region of `centNuisAtoms` (`|Δ_ββu_β|log(1/h) ≤ 2`: range of `f_{u,h}/f_{0,h}`). -/
theorem cgRU_bddOn (htend : Tendsto h atTop (𝓝 0)) (Cs : ℝ) {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)} {H : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2) :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).BddOn 𝒰 H := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  obtain ⟨c, C, hc, -, hr⟩ := centModelU_l2Rep_range_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm 2 (by norm_num)
  filter_upwards [h𝒰, centClip_ev hE hh htend] with n hn hcl u hu η hη
  refine ⟨|C| + |c| + 1, ⟨(cgRU_r_meas hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs n u η).aestronglyMeasurable,
    ae_of_all _ fun x => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hr n u (hcl _ (hn u hu η hη)) (hn u hu η hη) M.DrN (M.D2rN (centD2N L x₀ h))
    (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
    (fun _ x => ‖WithLp.ofLp x.1‖) η x
  rw [abs_le]
  constructor <;> cases abs_cases C <;> cases abs_cases c <;> linarith

/-- **`RegEnv`** for `w' = (1+|t|)^{-γ'}`: `ρ = |ω|_∞`, `w'∘ρ`, `M_a` measurable, `M_a ≤ |C_s|Δ_aa B_h`. -/
theorem cgRU_regEnv (Cs γ' : ℝ) :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).RegEnv (wN γ') := by
  have hρ : ∀ n, Measurable ((cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).ρ n) := fun n =>
    ((WithLp.measurable_ofLp _ _).comp measurable_fst).norm
  refine ⟨hρ, fun n => ((measurable_const.add (hρ n).abs).pow_const (-γ')).aestronglyMeasurable,
    fun n a => (measurable_const.mul (measurable_const.mul ((continuous_centEnv (hh n) a).measurable.comp
      ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable,
    Eventually.of_forall fun n a => ?_⟩
  obtain ⟨B, hB⟩ := centEnv_bdd (d := d) (fun j => (hF.order j).1) (hh n) (hh1 n)
  refine ⟨|Cs| * (centDelta Dd L x₀ h n a * B), fun x => ?_⟩
  show Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) ≤ _
  have hΔ0 := (hΔ n a).le
  have h0 := centEnv_nonneg (γ := γ) (h n) a (WithLp.ofLp x.1)
  calc Cs * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1))
      ≤ |Cs| * (centDelta Dd L x₀ h n a * centEnv γ (h n) a (WithLp.ofLp x.1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hΔ0 h0)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB a _) hΔ0) (abs_nonneg _)

/-- **`HW`** for `w' = (1+|t|)^{-γ'}`, `2γ' > d` (`l2Std_hW` for the radius `dist(ω,Λ_h^*)`, equal to `|ω|_∞`
`ν`-a.e.). -/
theorem cgRU_hW (Cs : ℝ) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).HW (wN γ') := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ
  set R' := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
    (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
    (l2RhoD h)
  have hW' : R'.HW (wN γ') := l2Std_hW (R := R') hh rfl rfl hγ'
  exact L2Rep.hW_congr (R' := R') rfl (fun n => (l2Std_rho_ae (R := R') hh rfl rfl n).mono fun x hx => hx.symm) hW'

/-- **`HN1on`**: `r_{u,η}` does not depend on `η`. -/
theorem cgRU_HN1on (Cs : ℝ) (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin (p + 2) → ℝ)) (H : Set (P3Vec r)) :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).HN1on w 𝒰 H :=
  ⟨0, Eventually.of_forall fun n u _ x => ⟨fun _ => 0, fun η _ =>
    ⟨(hasFDerivWithinAt_const ((cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).r n u η x) η H).congr
      (fun _ _ => rfl) rfl, by simp⟩⟩⟩

/-- **`HNmixOn`** with `Lη = 0` (`C_s ≥ 0`, `w ≥ 0`). -/
theorem cgRU_HNmixOn {Cs : ℝ} (hCs : 0 ≤ Cs) {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (𝒰 : ℕ → Set (Fin (p + 2) → ℝ))
    (H : Set (P3Vec r)) :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).HNmixOn w 𝒰 H (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun n u _ η _ x =>
    ⟨(hasFDerivWithinAt_const ((cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).r n u η x) η H).congr
      (fun _ _ => rfl) rfl, 0, hasFDerivWithinAt_const _ _ _, fun a => by
        rw [show ((0 : (Fin (p + 2) → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ) (Pi.single a 1)) = 0 from rfl, norm_zero]
        exact mul_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (centEnv_nonneg _ _ _))) (hw _)⟩

/-- **`RegDer`** with `Lη = 0`. -/
theorem cgRU_RegDer (Cs : ℝ) (𝒰 : ℕ → Set (Fin (p + 2) → ℝ)) (H : Set (P3Vec r)) :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).RegDer 𝒰 H (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun n u _ η _ => ⟨aestronglyMeasurable_clm_of_apply fun v =>
    (cgRU_Dr_meas hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs n u η v).aestronglyMeasurable,
    aestronglyMeasurable_const⟩


/-- **Joint `C¹` (`HC1on`)** on the region of `centNuisAtoms`: `Dj(u,η) = ∂_ur_u ∘ fst` (`r` does not depend on `η`),
continuous in `u` (`centModel_DrN_hasFDerivAt`), measurable in `x`, bounded by `∑_aC_bΔ_aaB_h`. -/
theorem cgRU_HC1on (htend : Tendsto h atTop (𝓝 0)) (Cs : ℝ) {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)} {H : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).pt n (WithLp.toLp 2 u) ∈
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2) :
    (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).HC1on 𝒰 H := by
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  obtain ⟨Cb, hCb, hR⟩ := centModelU_ratio_bounds_K hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 2 (by norm_num)
  filter_upwards [h𝒰, centClip_ev hE hh htend] with n hn hcl
  obtain ⟨Bh, hBh⟩ := centEnv_bdd (d := d) (fun j => (hF.order j).1) (hh n) (hh1 n)
  set fstL := ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r)
  refine ⟨fun w x => (M.DrN n w.1 η0 x).comp fstL, ∑ a, Cb * (centDelta Dd L x₀ h n a * Bh),
    fun x w hw => ?_, fun x => ?_, fun w _ => ?_, fun x w hw => ?_⟩
  · obtain ⟨hpt, -⟩ := hn w.1 hw.1 w.2 hw.2
    have hd := centModelU_r_hasFDerivAt hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
      (M.D2rN (centD2N L x₀ h))
      (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
      (fun _ x => ‖WithLp.ofLp x.1‖) n w.1 hpt x
    exact (hd.comp w (hasFDerivAt_fst (𝕜 := ℝ))).hasFDerivWithinAt
  · intro w hw
    obtain ⟨hpt, -⟩ := hn w.1 hw.1 w.2 hw.2
    have hc : ∀ a, ContinuousAt (fun u => M.DrN n u η0 x (Pi.single a 1)) w.1 := fun a =>
      (centModelU_DrN_hasFDerivAt hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n w.1 hpt
        x a).continuousAt
    have hg : ContinuousAt (fun u => M.DrN n u η0 x) w.1 := by
      rw [show (fun u => M.DrN n u η0 x) = fun u => ∑ a, (M.DrN n u η0 x (Pi.single a 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) a from
        funext fun u => M.DrN_eq_sum n u η0 x]
      exact tendsto_finsetSum _ fun a _ => (hc a).smul continuousAt_const
    exact ((((ContinuousLinearMap.compL ℝ ((Fin (p + 2) → ℝ) × P3Vec r) (Fin (p + 2) → ℝ) ℝ).flip
      fstL).continuous.continuousAt).comp (hg.comp continuousAt_fst)).continuousWithinAt
  · exact aestronglyMeasurable_clm_of_apply fun v =>
      (cgRU_Dr_meas hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs n w.1 η0 v.1).aestronglyMeasurable
  · obtain ⟨hpt, hβ⟩ := hn w.1 hw.1 w.2 hw.2
    have hb := (hR n w.1 hpt (hcl _ hβ) hβ x).1
    have hS0 : 0 ≤ ∑ a, Cb * (centDelta Dd L x₀ h n a * Bh) := le_trans
      (Finset.sum_nonneg fun a _ => abs_nonneg (M.DrN n w.1 η0 x (Pi.single a 1)))
      (Finset.sum_le_sum fun a _ => (hb a).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hBh a _) (hΔ n a).le) hCb))
    refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun v => ?_
    rw [ContinuousLinearMap.comp_apply, M.DrN_apply_eq_sum, Real.norm_eq_abs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    have h1 : |(fstL v) a| ≤ ‖v‖ := by
      have := norm_le_pi_norm (fstL v) a
      rw [Real.norm_eq_abs] at this
      exact this.trans (norm_fst_le v)
    have h2 : |M.DrN n w.1 η0 x (Pi.single a 1)| ≤ Cb * (centDelta Dd L x₀ h n a * Bh) :=
      (hb a).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBh a _) (hΔ n a).le) hCb)
    calc |(fstL v) a| * |M.DrN n w.1 η0 x (Pi.single a 1)| ≤ ‖v‖ * (Cb * (centDelta Dd L x₀ h n a * Bh)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring


/-- **`P3AllMatchesL2` for the centred grid** with the atoms `cgA`: spectral fields read on `R` (`of_l2Spec`), the
Gaussian KL identity (`P3CovData.kl_law`), (N) on the region of `centNuisAtoms` (`w' = (1+|t|)^{-(d/2+1)}`). -/
theorem cgMU_allMatchesL2 (htend : Tendsto h atTop (𝓝 0)) (Cs : ℝ)
    (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3AllMatchesL2 ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        (cgAU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs A0))
      (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData
      (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs) := by
  have hγ' : (d : ℝ) < 2 * ((d : ℝ) / 2 + 1) := by linarith
  refine P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.kl_law n u)
    fun calU H h5 hN => ?_
  obtain ⟨C₀, hC₀⟩ := h5
  obtain ⟨n₀, hn₀⟩ := hC₀.exists
  exact ⟨wN ((d : ℝ) / 2 + 1), C₀, d, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩,
    cgRU_hW hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs hγ',
    cgRU_regEnv hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs _,
    cgRU_bddOn hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend Cs
      (hN.mono fun n hn u hu η hη => (hn _ hu η hη).1.2.2),
    cgRU_HN1on hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs _ _ _⟩

/-- **`P3RegMatchesL2` for the centred grid** with the atoms `cgA` (`C_s ≥ 0`): (F5) and (E) are the model's own
(the local atoms are read on `R`), the rest on the region of `centNuisAtoms` (`η = η₀`, `ϑ₀+Δₙu ∈ Θ'ₙ`,
`|Δ_ββu_β|log(1/h) ≤ 2`). -/
theorem cgMU_regMatchesL2 (htend : Tendsto h atTop (𝓝 0)) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3RegMatchesL2 ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        (cgAU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs A0))
      (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs) where
  reg := fun calU H h5 hEn hN => by
    have hγ' : (d : ℝ) < 2 * ((d : ℝ) / 2 + 1) := by linarith
    obtain ⟨C₀, hC₀⟩ := h5
    obtain ⟨n₀, hn₀⟩ := hC₀.exists
    have hw : ∀ t, 0 ≤ wN ((d : ℝ) / 2 + 1) t := fun t => by unfold wN; positivity
    exact ⟨wN ((d : ℝ) / 2 + 1), C₀, d, fun _ _ _ _ => 0, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩,
      cgRU_hW hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs hγ',
      cgRU_regEnv hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs _,
      cgRU_bddOn hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend Cs
        (hN.mono fun n hn u hu η hη => (hn _ hu η hη).1.2.2),
      cgRU_HN1on hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs _ _ _,
      hEn.mono fun n hn u hu η hη => hn _ hu η hη,
      cgRU_HC1on hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend Cs
        (hN.mono fun n hn u hu η hη => (hn _ hu η hη).1.2),
      cgRU_HNmixOn hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ hCs hw _ _,
      cgRU_RegDer hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs _ _⟩

/-- **The three inputs of `thm:lk-main`(d) for the centred grid** (`P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` of
`toCovData.toCovData`), with the atoms `cgA` of `centHypGlobalVerif`, one `C_b` for all `C_s ≥ max(C_b,1)`. -/
theorem cgMU_lk_d (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ (A0 : P3Atoms (p + 2) r (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
        (nobs : ℕ → ℝ),
      P3LkSupMatWithin ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
          (cgAU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs A0)) nobs
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData ∧
      P3LkKLMat ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
          (cgAU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs A0)) nobs
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData ∧
      P3LkTailHS ((cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
          (cgAU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs A0)) nobs
        (cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData := by
  obtain ⟨Cb, hCb, hRep⟩ := cgMU_repMatchesL2 hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ hd htend hDd hDd0
    hgrid hG
  refine ⟨Cb, hCb, fun Cs hCs A0 nobs => ?_⟩
  have hCs0 : 0 ≤ Cs := le_trans zero_le_one (le_trans (le_max_right _ _) hCs)
  exact p3Lk_d_of_l2 (hRep Cs hCs A0 nobs)
    (cgMU_allMatchesL2 hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend Cs A0)
    (cgMU_regMatchesL2 hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ htend hCs0 A0)

end CentU

end MLEJets.Bridge
