import MLEJets.Bridge.GridCentNearSymb
import MLEJets.Bridge.L2PaperWrap
import MLEJets.Bridge.ConcreteP3Atoms
import MLEJets.Bridge.P3AllMatchesL2N

/-!
# `thm:grid` (unknown smoothness), the `L²` d-triple for the centred grid

Paper: `supp/part3.tex`, `sec:lk-hyp` (conditions (c), (N)), `thm:lk-main`(d), the centred model of `sec:unknown`.

General:
* `L2Rep.hW_congr`: `HW` depends on the radius only `ν`-a.e.;
* `P3FoldModelN.DrN_apply_eq_sum`, `P3FoldModelN.DrN_eq_sum`: `∂_ur_u = ∑_a ∂_{u_a}r_u e_aᵀ`.

For `cgM` with the representation `cgR C_s` and atoms `cgA C_s A0` of `centHypGlobalVerif`
(`((centNuisAtoms A0).withL2Spec R).withL2Local R d SigU`, envelopes `C_sΔ_aaM^h_a`, radius `|ω|_∞`):
* `cgM_repMatchesL2`: **`P3RepMatchesL2`** (whitening `P3FoldCov.l2Rep_whitens`, `toCovData_isDeriv`, `sigD_le` by
  definition, (F4) from `centModel_localM_Cs`), one `C_b` for all `C_s ≥ max(C_b,1)`;
* `cgR_bddOn`, `cgR_regEnv`, `cgR_hW`, `cgR_HN1on`, `cgR_HNmixOn`, `cgR_RegDer`, `cgR_HC1on`: the side conditions
  of (c) and (N) on the region of `centNuisAtoms` (`η = η₀`, `ϑ₀+Δₙu ∈ Θ'ₙ`, `|Δ_ββu_β|log(1/h) ≤ 2`); `r_{u,η}`
  does not depend on `η`, so the `η`-derivatives vanish (`Lη = 0`);
* `cgM_allMatchesL2`, `cgM_regMatchesL2`: **`P3AllMatchesL2`** (`of_l2Spec`, `kl_law`) and **`P3RegMatchesL2`**;
* `cgM_lk_d`: **`P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS`** of `toCovData.toCovData` (`p3Lk_d_of_l2`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **`HW` depends on the radius only `ν`-a.e.** (general): `R.HW w` from `R'.HW w` when `ν = ν'` and `ρ = ρ'` a.e. -/
theorem L2Rep.hW_congr {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {mm : ℕ → ℕ} {X : Type*}
    [MeasurableSpace X] {R R' : L2Rep q N mm X} {w : ℝ → ℝ} (hν : R.ν = R'.ν)
    (hρ : ∀ n, ∀ᵐ x ∂R.ν n, R.ρ n x = R'.ρ n x) (h : R'.HW w) : R.HW w := by
  obtain ⟨h1, h2, τ, hτ, hev⟩ := h
  refine ⟨h1, h2, τ, hτ, hev.mono fun n hn A hA => ?_⟩
  obtain ⟨hi, hle⟩ := hn A hA
  have hS : {x | A < R.ρ n x} =ᵐ[R.ν n] {x | A < R'.ρ n x} :=
    (hρ n).mono fun x hx => by
      simp only [Set.mem_ofPred_eq, hx]
  have hres : (R.ν n).restrict {x | A < R.ρ n x} = (R'.ν n).restrict {x | A < R'.ρ n x} := by
    rw [Measure.restrict_congr_set hS, hν]
  have hfun : (fun x => w (R.ρ n x) ^ 2) =ᵐ[(R'.ν n).restrict {x | A < R'.ρ n x}] fun x => w (R'.ρ n x) ^ 2 := by
    rw [← hres]
    exact ae_restrict_of_ae ((hρ n).mono fun x hx => by simp only [hx])
  refine ⟨?_, ?_⟩
  · rw [hres]; exact hi.congr hfun.symm
  · show ∫ x, w (R.ρ n x) ^ 2 ∂(R.ν n).restrict {x | A < R.ρ n x} ≤ τ A
    rw [hres, integral_congr_ae hfun]; exact hle

/-- `∂_ur_u(x)v = ∑_a v_a ∂_{u_a}r_u(x)` for the `L²` representation of a `P3FoldModelN`. -/
lemma P3FoldModelN.DrN_apply_eq_sum {q r : ℕ} (M : P3FoldModelN q r d) (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r)
    (x : EuclideanSpace ℝ (Fin d) × Fin 2) (v : Fin q → ℝ) :
    M.DrN n u η x v = ∑ a, v a * M.DrN n u η x (Pi.single a 1) := by
  simp only [P3FoldModelN.DrN_single]
  simp [P3FoldModelN.DrN, mul_comm]

lemma P3FoldModelN.DrN_eq_sum {q r : ℕ} (M : P3FoldModelN q r d) (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r)
    (x : EuclideanSpace ℝ (Fin d) × Fin 2) :
    M.DrN n u η x = ∑ a, (M.DrN n u η x (Pi.single a 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a := by
  ext v
  rw [M.DrN_apply_eq_sum]
  simp [mul_comm]

section Cent

variable {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- **`P3RepMatchesL2` for the centred grid** with the atoms and representation of `centHypGlobalVerif`. -/
theorem cgM_repMatchesL2 (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
        (nobs : ℕ → ℝ),
      let M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => Cs * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let A := ((centNuisAtoms hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ A0).withL2Spec R).withL2Local R d
        M.toFoldCov.toCovData.SigU
      P3RepMatchesL2 (M.toFoldCov.toCovData.toModel A) nobs M.toFoldCov.toCovData.toCovData R M.sqrtW := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨Cb, hCb, hLoc⟩ := centModel_localM_Cs hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1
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
abbrev cgR (Cs : ℝ) := (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).l2Rep
  (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).DrN
  ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).D2rN (centD2N L x₀ h))
  (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
  (fun _ x => ‖WithLp.ofLp x.1‖)

/-- The atoms of `centHypGlobalVerif`. -/
abbrev cgA (Cs : ℝ)
    (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :=
  ((centNuisAtoms hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ A0).withL2Spec
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs)).withL2Local
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs) d
    (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.SigU

lemma cgR_r_meas (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) :
    Measurable ((cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).r n u η) := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  have h1 := P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n (WithLp.toLp 2 u))) (M.h n)
  have h0 := P3FoldModelN.foldE_meas (M.fθ_meas n _ (M.ptS_mem n 0)) (M.h n)
  exact ((h1.comp measurable_fst).div (h0.comp measurable_fst)).sub_const 1

lemma cgR_Dr_meas (Cs : ℝ) (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (v : Fin (p + 2) → ℝ) :
    Measurable (fun x => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).DrN n u η x v) := by
  rw [show (fun x => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).DrN n u η x v) = fun x =>
      ∑ a, v a * (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).DrN n u η x (Pi.single a 1) from
    funext fun x => P3FoldModelN.DrN_apply_eq_sum _ n u η x v]
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul
    (centModel_DrN_measurable hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n u a)

/-- **`BddOn`** on the region of `centNuisAtoms` (`|Δ_ββu_β|log(1/h) ≤ 2`: range of `f_{u,h}/f_{0,h}`). -/
theorem cgR_bddOn (Cs : ℝ) {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)} {H : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2) :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).BddOn 𝒰 H := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  obtain ⟨c, C, hc, -, hr⟩ := centModel_l2Rep_range_K hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    hΔ hh hh1 hm 2 (by norm_num)
  filter_upwards [h𝒰] with n hn u hu η hη
  refine ⟨|C| + |c| + 1, ⟨(cgR_r_meas hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs n u η).aestronglyMeasurable,
    ae_of_all _ fun x => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hr n u (hn u hu η hη) M.DrN (M.D2rN (centD2N L x₀ h))
    (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
    (fun _ x => ‖WithLp.ofLp x.1‖) η x
  rw [abs_le]
  constructor <;> cases abs_cases C <;> cases abs_cases c <;> linarith

/-- **`RegEnv`** for `w' = (1+|t|)^{-γ'}`: `ρ = |ω|_∞`, `w'∘ρ`, `M_a` measurable, `M_a ≤ |C_s|Δ_aa B_h`. -/
theorem cgR_regEnv (Cs γ' : ℝ) :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).RegEnv (wN γ') := by
  have hρ : ∀ n, Measurable ((cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).ρ n) := fun n =>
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
theorem cgR_hW (Cs : ℝ) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).HW (wN γ') := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ
  set R' := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
    (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
    (l2RhoD h)
  have hW' : R'.HW (wN γ') := l2Std_hW (R := R') hh rfl rfl hγ'
  exact L2Rep.hW_congr (R' := R') rfl (fun n => (l2Std_rho_ae (R := R') hh rfl rfl n).mono fun x hx => hx.symm) hW'

/-- **`HN1on`**: `r_{u,η}` does not depend on `η`. -/
theorem cgR_HN1on (Cs : ℝ) (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin (p + 2) → ℝ)) (H : Set (P3Vec r)) :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).HN1on w 𝒰 H :=
  ⟨0, Eventually.of_forall fun n u _ x => ⟨fun _ => 0, fun η _ =>
    ⟨(hasFDerivWithinAt_const ((cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).r n u η x) η H).congr
      (fun _ _ => rfl) rfl, by simp⟩⟩⟩

/-- **`HNmixOn`** with `Lη = 0` (`C_s ≥ 0`, `w ≥ 0`). -/
theorem cgR_HNmixOn {Cs : ℝ} (hCs : 0 ≤ Cs) {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (𝒰 : ℕ → Set (Fin (p + 2) → ℝ))
    (H : Set (P3Vec r)) :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).HNmixOn w 𝒰 H (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun n u _ η _ x =>
    ⟨(hasFDerivWithinAt_const ((cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).r n u η x) η H).congr
      (fun _ _ => rfl) rfl, 0, hasFDerivWithinAt_const _ _ _, fun a => by
        rw [show ((0 : (Fin (p + 2) → ℝ) →L[ℝ] P3Vec r →L[ℝ] ℝ) (Pi.single a 1)) = 0 from rfl, norm_zero]
        exact mul_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (centEnv_nonneg _ _ _))) (hw _)⟩

/-- **`RegDer`** with `Lη = 0`. -/
theorem cgR_RegDer (Cs : ℝ) (𝒰 : ℕ → Set (Fin (p + 2) → ℝ)) (H : Set (P3Vec r)) :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).RegDer 𝒰 H (fun _ _ _ _ => 0) :=
  Eventually.of_forall fun n u _ η _ => ⟨aestronglyMeasurable_clm_of_apply fun v =>
    (cgR_Dr_meas hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs n u η v).aestronglyMeasurable,
    aestronglyMeasurable_const⟩


/-- **Joint `C¹` (`HC1on`)** on the region of `centNuisAtoms`: `Dj(u,η) = ∂_ur_u ∘ fst` (`r` does not depend on `η`),
continuous in `u` (`centModel_DrN_hasFDerivAt`), measurable in `x`, bounded by `∑_aC_bΔ_aaB_h`. -/
theorem cgR_HC1on (Cs : ℝ) {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)} {H : Set (P3Vec r)}
    (h𝒰 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).pt n (WithLp.toLp 2 u) ∈
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).Θ' n ∧
      |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| * Real.log (1 / h n) ≤ 2) :
    (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs).HC1on 𝒰 H := by
  set M := cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ with hMdef
  obtain ⟨Cb, hCb, hR⟩ := centModel_ratio_bounds_K hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ
    hh hh1 hm 2 (by norm_num)
  filter_upwards [h𝒰] with n hn
  obtain ⟨Bh, hBh⟩ := centEnv_bdd (d := d) (fun j => (hF.order j).1) (hh n) (hh1 n)
  set fstL := ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) (P3Vec r)
  refine ⟨fun w x => (M.DrN n w.1 η0 x).comp fstL, ∑ a, Cb * (centDelta Dd L x₀ h n a * Bh),
    fun x w hw => ?_, fun x => ?_, fun w _ => ?_, fun x w hw => ?_⟩
  · obtain ⟨hpt, -⟩ := hn w.1 hw.1 w.2 hw.2
    have hd := centModel_r_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm
      (M.D2rN (centD2N L x₀ h))
      (fun n a x => Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x))
      (fun _ x => ‖WithLp.ofLp x.1‖) n w.1 hpt x
    exact (hd.comp w (hasFDerivAt_fst (𝕜 := ℝ))).hasFDerivWithinAt
  · intro w hw
    obtain ⟨hpt, -⟩ := hn w.1 hw.1 w.2 hw.2
    have hc : ∀ a, ContinuousAt (fun u => M.DrN n u η0 x (Pi.single a 1)) w.1 := fun a =>
      (centModel_DrN_hasFDerivAt hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1 hm n w.1 hpt
        x a).continuousAt
    have hg : ContinuousAt (fun u => M.DrN n u η0 x) w.1 := by
      rw [show (fun u => M.DrN n u η0 x) = fun u => ∑ a, (M.DrN n u η0 x (Pi.single a 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + 2) => ℝ) a from
        funext fun u => M.DrN_eq_sum n u η0 x]
      exact tendsto_finsetSum _ fun a _ => (hc a).smul continuousAt_const
    exact ((((ContinuousLinearMap.compL ℝ ((Fin (p + 2) → ℝ) × P3Vec r) (Fin (p + 2) → ℝ) ℝ).flip
      fstL).continuous.continuousAt).comp (hg.comp continuousAt_fst)).continuousWithinAt
  · exact aestronglyMeasurable_clm_of_apply fun v =>
      (cgR_Dr_meas hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs n w.1 η0 v.1).aestronglyMeasurable
  · obtain ⟨hpt, hβ⟩ := hn w.1 hw.1 w.2 hw.2
    have hb := (hR n w.1 hpt hβ x).1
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
theorem cgM_allMatchesL2 (Cs : ℝ)
    (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3AllMatchesL2 ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        (cgA hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs A0))
      (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData
      (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs) := by
  have hγ' : (d : ℝ) < 2 * ((d : ℝ) / 2 + 1) := by linarith
  refine P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.kl_law n u)
    fun calU H h5 hN => ?_
  obtain ⟨C₀, hC₀⟩ := h5
  obtain ⟨n₀, hn₀⟩ := hC₀.exists
  exact ⟨wN ((d : ℝ) / 2 + 1), C₀, d, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩,
    cgR_hW hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs hγ',
    cgR_regEnv hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs _,
    cgR_bddOn hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs
      (hN.mono fun n hn u hu η hη => (hn _ hu η hη).1.2.2),
    cgR_HN1on hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs _ _ _⟩

/-- **`P3RegMatchesL2` for the centred grid** with the atoms `cgA` (`C_s ≥ 0`): (F5) and (E) are the model's own
(the local atoms are read on `R`), the rest on the region of `centNuisAtoms` (`η = η₀`, `ϑ₀+Δₙu ∈ Θ'ₙ`,
`|Δ_ββu_β|log(1/h) ≤ 2`). -/
theorem cgM_regMatchesL2 {Cs : ℝ} (hCs : 0 ≤ Cs)
    (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N) :
    P3RegMatchesL2 ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
        (cgA hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs A0))
      (cgR hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs) where
  reg := fun calU H h5 hEn hN => by
    have hγ' : (d : ℝ) < 2 * ((d : ℝ) / 2 + 1) := by linarith
    obtain ⟨C₀, hC₀⟩ := h5
    obtain ⟨n₀, hn₀⟩ := hC₀.exists
    have hw : ∀ t, 0 ≤ wN ((d : ℝ) / 2 + 1) t := fun t => by unfold wN; positivity
    exact ⟨wN ((d : ℝ) / 2 + 1), C₀, d, fun _ _ _ _ => 0, ⟨hn₀.1, hC₀.mono fun n hn => hn.2⟩,
      cgR_hW hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs hγ',
      cgR_regEnv hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs _,
      cgR_bddOn hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs
        (hN.mono fun n hn u hu η hη => (hn _ hu η hη).1.2.2),
      cgR_HN1on hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs _ _ _,
      hEn.mono fun n hn u hu η hη => hn _ hu η hη,
      cgR_HC1on hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs
        (hN.mono fun n hn u hu η hη => (hn _ hu η hη).1.2),
      cgR_HNmixOn hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hCs hw _ _,
      cgR_RegDer hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs _ _⟩

/-- **The three inputs of `thm:lk-main`(d) for the centred grid** (`P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` of
`toCovData.toCovData`), with the atoms `cgA` of `centHypGlobalVerif`, one `C_b` for all `C_s ≥ max(C_b,1)`. -/
theorem cgM_lk_d (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      ∀ (A0 : P3Atoms (p + 2) r (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.N)
        (nobs : ℕ → ℝ),
      P3LkSupMatWithin ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
          (cgA hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs A0)) nobs
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData ∧
      P3LkKLMat ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
          (cgA hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs A0)) nobs
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData ∧
      P3LkTailHS ((cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toModel
          (cgA hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs A0)) nobs
        (cgM hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ).toFoldCov.toCovData.toCovData := by
  obtain ⟨Cb, hCb, hRep⟩ := cgM_repMatchesL2 hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hd htend hDd hDd0
    hgrid hG
  refine ⟨Cb, hCb, fun Cs hCs A0 nobs => ?_⟩
  have hCs0 : 0 ≤ Cs := le_trans zero_le_one (le_trans (le_max_right _ _) hCs)
  exact p3Lk_d_of_l2 (hRep Cs hCs A0 nobs)
    (cgM_allMatchesL2 hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ Cs A0)
    (cgM_regMatchesL2 hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hΔ hCs0 A0)

end Cent

end MLEJets.Bridge
