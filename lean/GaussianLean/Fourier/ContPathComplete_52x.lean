import Mathlib
import GaussianLean.Fourier.ContPathCLTJ0_52s
import GaussianLean.Fourier.LocalStationarity
import GaussianLean.Lattice.AvgComplete_52x
import GaussianLean.Lattice.Counting

/-!
# Companion `thm:clt` (continuous path), Step 2, item 3 (completion) for `J = 0`

Companion paper, proof of `thm:clt`, Step 2, item 3, with one basis function: the weights are flat,
`u_t(k) = t₀/√#𝒦_N`, so the completion term is `t₀² #𝒦_N⁻¹ ∑_{k} |∑_{ℓ ∈ 𝒦_N} |r_{kℓ}|² - κ|`. It tends to `0`
(`avg_complete_tendsto_52x`) with

* `|r_{kℓ}|² = corrSq f χ̂ k (ℓ-k)` (`specRSq_eq_corrSq_52x`, from the bridge `Σ = conj locCov`, `v = locVar`);
* domination `|r_{kℓ}|² ≤ K²(1+|ℓ-k|)^{-(d+1)}` (Lemma `lem:loc`, `spec_loc_bounds_52s`);
* local stationarity `|r_{k,k+m}|² → |ρ(m)|²` uniformly on `|m| ≤ r` as `|k| → ∞` (Lemma `lem:locstat`; here a
  hypothesis `LocStatUnif_52x`, discharged in `MLEJets/Bridge/ContPathCompleteJ0_52x.lean` from the library's
  `lem_locstat_local`), with `κ = ∑_{m ∈ ℤ^d} |ρ(am)|²` (`kappaLat_52x`, `ρ = corrP/corrP(0)`);
* bad frequencies: a fixed ball and the boundary layer of `𝒦_N` (`bad_ratio_KN_52x`, from the library's
  `layer_ratio_tendsto` and `#𝒦_N ≥ c(N+1)^d`, `card_KN_lower_52x`, a consequence of Lemma `lem:G`).

Main results: `step2_complete_J0_52x`, `card_KN_lower_52x`, `bad_ratio_KN_52x`, `summable_rhoSq_lattice_52x`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Matrix
open scoped Topology ComplexConjugate

namespace GaussianLean.ContPathR52x

open GaussianLean.ContPathR52s

variable {d : ℕ}

/-- With constant regressors `a ≡ 1` the weights are flat, `u_t(k) = t₀/√#𝒦`. -/
lemma uW_const_one_52x {ι : Type*} {K : Finset ι} {a : ι → Fin 1 → ℝ} (ha : ∀ k, a k = fun _ => 1)
    (hK : 0 < K.card) (t : Fin 1 → ℝ) (k : ι) : uW K a t k = t 0 / Real.sqrt K.card := by
  have hn : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hG : gramOn K a = (K.card : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [gramOn, Matrix.sum_apply, Matrix.vecMulVec_apply, ha]
  have hGi : (gramOn K a)⁻¹ = (K.card : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hG, smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hn.ne', one_smul]
  have hD : gramDiag K a 0 = K.card := by simp [gramDiag, ha]
  unfold uW sqrtD
  rw [hGi, ha k]
  have hs : Real.sqrt (K.card : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply]
  simp
  field_simp
  rw [hD, mul_assoc, Real.mul_self_sqrt hn.le]

/-- `|r_{kℓ}|²` of the continuous-path coefficients is the `corrSq` of the library (`lem:locstat`). -/
theorem specRSq_eq_corrSq_52x {f χ : Freq d → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s)
    (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (a : ℝ) (k l : Fin d → ℤ) :
    specRSq_52s (sgL_52s f χ a) k l =
      corrSq f (paperFT fun t => (χ t : ℂ)) (latticePt d a k) (latticePt d a (l - k)) := by
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow ω)
  have e : latticePt d a k + latticePt d a (l - k) = latticePt d a l := by
    rw [← latticePt_sub]; abel
  unfold specRSq_52s corrSq
  rw [show sgL_52s f χ a = specSigma_52s (specMeasure_52s f) volume χ (latticePt d a) from rfl]
  rw [e, specSigma_eq_conj_locCov_52s hf hf0, Complex.norm_conj, specVar_eq_locVar'_52s hc hlow hup hs hf hχ hcs,
    specVar_eq_locVar'_52s hc hlow hup hs hf hχ hcs]

/-- `κ = ∑_{m ∈ ℤ^d} |ρ(am)|²`, `|ρ|² = rhoSq` (`ρ = corrP/corrP(0)`). For `A = χ̂` and `a = 2π/L`, Parseval on the
torus identifies it with the paper's `κ_χ = L^d ∫χ⁴/(∫χ²)²` when `supp χ` lies in a cube of side `L`. -/
noncomputable def kappaLat_52x (A : Freq d → ℂ) (a : ℝ) : ℝ := ∑' m : Fin d → ℤ, rhoSq A (latticePt d a m)

lemma rhoSq_nonneg_52x (A : Freq d → ℂ) (m : Freq d) : 0 ≤ rhoSq A m := by
  unfold rhoSq; positivity

/-- `m ↦ |ρ(am)|²` is summable on `ℤ^d`. -/
theorem summable_rhoSq_lattice_52x {A : Freq d → ℂ} (hA : RapidDecay A) {a : ℝ} (ha : 0 < a) :
    Summable fun m : Fin d → ℤ => rhoSq A (latticePt d a m) := by
  set Mx : ℝ := (d : ℝ) + 1
  have hMx : 0 ≤ Mx := by positivity
  obtain ⟨KP, hKP⟩ := corrP_decay hA hMx
  have hs := (summable_one_add_norm_lattice (d := d) ha (M := Mx) (by simp only [Mx]; linarith)).mul_left
    (KP ^ 2 / (∫ η, ‖A η‖ ^ 2) ^ 2)
  refine Summable.of_nonneg_of_le (fun m => rhoSq_nonneg_52x A _) (fun m => ?_) hs
  set x := (1 + ‖latticePt d a m‖) ^ (-Mx)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (latticePt d a m)])
    (by linarith)
  have h1 : ‖corrP A (latticePt d a m)‖ ^ 2 ≤ KP ^ 2 * x := by
    have h := hKP (latticePt d a m)
    have h2 : ‖corrP A (latticePt d a m)‖ ^ 2 ≤ (KP * x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have : (KP * x) ^ 2 ≤ KP ^ 2 * x := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith
  unfold rhoSq
  rw [div_mul_eq_mul_div, mul_comm (KP ^ 2) x, ← mul_comm]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Lemma `lem:locstat`, uniform qualitative form**: `|r_{k,k+m}|² → |ρ(m)|²` uniformly on `|m| ≤ r` as
`|k| → ∞`. (The paper's rate `C_M(1+|m|)^{-M}|k|^{-1}` implies it.) -/
def LocStatUnif_52x (f : Freq d → ℝ) (A : Freq d → ℂ) : Prop :=
  ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ k m : Freq d, ρ ≤ ‖k‖ → ‖m‖ ≤ r → |corrSq f A k m - rhoSq A m| ≤ η

/-- The rate form of `lem:locstat` (library `lem_locstat_local`, `M = 0`) implies the uniform form. -/
theorem locStatUnif_of_rate_52x {f : Freq d → ℝ} {A : Freq d → ℂ} {K : ℝ}
    (H : ∀ k m : Freq d, |corrSq f A k m - rhoSq A m| ≤ K * (1 + ‖m‖) ^ (-(0 : ℝ)) * (1 + ‖k‖) ^ (-1 : ℝ)) :
    LocStatUnif_52x f A := by
  intro η hη r
  refine ⟨|K| / η, fun k m hk _ => (H k m).trans ?_⟩
  rw [neg_zero, rpow_zero, mul_one, rpow_neg_one]
  have hk1 : 0 < 1 + ‖k‖ := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hk1]
  have : |K| ≤ η * ‖k‖ := by rwa [div_le_iff₀ hη, mul_comm] at hk
  nlinarith [le_abs_self K, norm_nonneg k]

/-- **`lem:locstat` under the paper's (B2) gradient bound** (library `lem_locstat_local`): if
`‖∇f(ω)‖ ≤ L'(1+|ω|)^{-1} f(ω)` for `|ω| > R₀`, the uniform local stationarity holds for every taper. -/
theorem locStatUnif_of_grad_52x {f χ : Freq d → ℝ} {c C s L' R₀ : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hfm : Measurable f)
    (hR₀ : 0 ≤ R₀) (hfd : ∀ ω : Freq d, R₀ < ‖ω‖ → DifferentiableAt ℝ f ω)
    (hgrad : ∀ ω : Freq d, R₀ < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L' * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) :
    LocStatUnif_52x f (paperFT fun t => (χ t : ℂ)) := by
  have hA : RapidDecay (paperFT fun t => (χ t : ℂ)) := paperFT_rapidDecay hχ hcs
  have hAc : Continuous (paperFT fun t => (χ t : ℂ)) := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨K, hK⟩ := lem_locstat_local hc hlow hup hfm hR₀ hfd hgrad hA hAc hχ0 (M := 0) le_rfl
  exact locStatUnif_of_rate_52x hK

section Model

variable {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ} {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR L K₀ : ℝ}

/-- **`#𝒦_N ≥ c (N+1)^d`** eventually (Lemma `lem:G` with `J = 0`: `H_{N,00} = #𝒦_N`). -/
theorem card_KN_lower_52x (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * ((N : ℝ) + 1) ^ d ≤ ((KN_52s d L K₀ N).card : ℝ) := by
  set a := 2 * π / L with ha_def
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨c0, hc0, hB0⟩ := HD.B0_lower hA hAc hχ0
  have hB0ne : ∀ m, contB0_52s (b 0) χ a m ≠ 0 := fun m =>
    (lt_of_lt_of_le (mul_pos hc0 (rpow_pos_of_pos (by positivity) _)) (hB0 _)).ne'
  have hone := contReg_J0_52s hB0ne
  have hγ00 : γ 0 + γ 0 < (d : ℝ) := by
    rw [HV.gamma_zero, add_zero]; exact_mod_cast hd
  have hscal := gram_scaled_tendsto_52s HV he_even hχ hcs hχ0 hd hL hK 0 0 hγ00
  have hI := integral_profC_sq_pos_52s HV he_even hd 0 hγ00 (hne 0)
  set cK := (L / (2 * π)) ^ d *
    (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ 0 u * profC_52s e γ 0 u) / 2
  have hcK : 0 < cK := by
    have hL2 : 0 < (L / (2 * π)) ^ d := by positivity
    exact div_pos (mul_pos hL2 hI) two_pos
  have hcard : ∀ N : ℕ, gramOn (KN_52s d L K₀ N) (contReg_52s b χ a) 0 0 =
      ((KN_52s d L K₀ N).card : ℝ) := fun N => by
    rw [gramOn_apply']; simp [hone]
  have hev := hscal.eventually (lt_mem_nhds (half_lt_self hcK))
  refine ⟨cK / 2, by positivity, ?_⟩
  filter_upwards [hev] with N hN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcN : gramOn (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ a) 0 0 =
      ((KN_52s d L K₀ N).card : ℝ) := hcard N
  rw [hcN] at hN
  have hRp : ((N : ℝ) + 1)⁻¹ ^ ((d : ℝ) - (γ 0 + γ 0)) = (((N : ℝ) + 1) ^ d)⁻¹ := by
    rw [HV.gamma_zero, add_zero, sub_zero, rpow_natCast, inv_pow]
  rw [hRp] at hN
  have hp : 0 < ((N : ℝ) + 1) ^ d := by positivity
  have := hN.le
  rw [inv_mul_eq_div, le_div_iff₀ hp] at this
  exact this

end Model

/-- **The bad frequencies of `𝒦_N` are a vanishing fraction** (a fixed ball and the boundary layer of width `r`;
Lemma `lem:noconc`), given `#𝒦_N ≥ c(N+1)^d`. -/
theorem bad_ratio_KN_52x (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (hcard : ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * ((N : ℝ) + 1) ^ d ≤ ((KN_52s d L K₀ N).card : ℝ)) (ρ r : ℝ) :
    Tendsto (fun N => (((KN_52s d L K₀ N).filter fun k => ‖freqPt L k‖ < ρ ∨
      k ∈ bdryLayer (2 * π / L) (KN_52s d L K₀ N) r).card : ℝ) / (KN_52s d L K₀ N).card) atTop (𝓝 0) := by
  classical
  obtain ⟨c0, hc0, hev⟩ := hcard
  have hR : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * envRate d 0 ((N : ℝ) + 1) ≤ ((KN_52s d L K₀ N).card : ℝ) := by
    refine ⟨c0, hc0, ?_⟩
    filter_upwards [hev] with N hN
    simp only [envRate, mul_zero, sub_zero, hdR, ↓reduceIte, rpow_natCast]
    exact hN
  have hlay := GaussianLean.layer_ratio_tendsto hd hL hK le_rfl (by simp) hR hD r
  simp only [mul_zero, neg_zero, rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hlay
  set ρ' := max ρ 0
  have hball : ∀ N, (((KN_52s d L K₀ N).filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) ≤ (ρ' * L / π + 1) ^ d :=
    fun N => TaperGrid.card_lat_le_of_norm_le hL (le_max_right _ _) fun m hm =>
      ((Finset.mem_filter.1 hm).2.le.trans (le_max_left _ _))
  have hlim2 : Tendsto (fun N : ℕ => (ρ' * L / π + 1) ^ d / c0 * (((N : ℝ) + 1) ^ d)⁻¹) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop hd.ne').comp hR).inv_tendsto_atTop.const_mul ((ρ' * L / π + 1) ^ d / c0)
    simpa using this
  have hball' : Tendsto (fun N => (((KN_52s d L K₀ N).filter fun k => ‖freqPt L k‖ < ρ).card : ℝ) /
      (KN_52s d L K₀ N).card) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlim2
    filter_upwards [hev] with N hN
    have hp : 0 < ((N : ℝ) + 1) ^ d := by positivity
    have hn : 0 < ((KN_52s d L K₀ N).card : ℝ) := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ hn]
    calc _ ≤ (ρ' * L / π + 1) ^ d := hball N
      _ = (ρ' * L / π + 1) ^ d / c0 * ((N + 1 : ℝ) ^ d)⁻¹ * (c0 * ((N : ℝ) + 1) ^ d) := by
          field_simp
      _ ≤ _ := by gcongr
  have hsum := hball'.add hlay
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) (Eventually.of_forall fun N => ?_) hsum
  rw [← add_div]
  gcongr
  rw [Finset.filter_or]
  have h1 := Finset.card_union_le ((KN_52s d L K₀ N).filter fun k => ‖freqPt L k‖ < ρ)
    ((KN_52s d L K₀ N).filter fun k => k ∈ bdryLayer (2 * π / L) (KN_52s d L K₀ N) r)
  have h2 : ((KN_52s d L K₀ N).filter fun k => k ∈ bdryLayer (2 * π / L) (KN_52s d L K₀ N) r).card ≤
      (bdryLayer (2 * π / L) (KN_52s d L K₀ N) r).card :=
    Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2
  have h4 := Nat.cast_le (α := ℝ) |>.2 (h1.trans (add_le_add le_rfl h2))
  rw [Nat.cast_add] at h4
  exact h4

section Model2

variable {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ} {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR L K₀ : ℝ}

/-- **Step 2, item 3 (completion) for `J = 0`, continuous path**, from the uniform local stationarity
(`LocStatUnif_52x`), with `κ = kappaLat_52x χ̂ (2π/L)`. -/
theorem step2_complete_J0_52x (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (he_even : ∀ j y, e j (-y) = e j y) (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    (HLS : LocStatUnif_52x f (paperFT fun t => (χ t : ℂ))) (t : Fin 1 → ℝ) :
    Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N,
      uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k ^ 2 *
      |∑ l ∈ KN_52s d L K₀ N, specRSq_52s (sgL_52s f χ (2 * π / L)) k l -
        kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L)|) atTop (𝓝 0) := by
  classical
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  have hs : 0 ≤ 2 * β := by linarith [HD.beta_nonneg]
  have hlow : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω := fun ω => (hfb ω).1
  have hup : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => (hfb ω).2
  set Mx : ℝ := (d : ℝ) + 1 with hMx_def
  have hMx0 : 0 ≤ Mx := by positivity
  have hMxd : (d : ℝ) < Mx := by linarith
  obtain ⟨Kc, hKc0, hKc⟩ := spec_loc_bounds_52s hcf hlow hup hs HD.f_meas hχ hcs hχ0 (latticePt d a) hMx0
  have hv := specVar_pos_52s hcf hlow hup hs HD.f_meas hχ hcs hχ0 (latticePt d a)
  obtain ⟨c0, hc0, hB0⟩ := HD.B0_lower hA hAc hχ0
  have hB0ne : ∀ m, contB0_52s (b 0) χ a m ≠ 0 := fun m =>
    (lt_of_lt_of_le (mul_pos hc0 (rpow_pos_of_pos (by positivity) _)) (hB0 _)).ne'
  have hone := contReg_J0_52s hB0ne
  have hcard := card_KN_lower_52x HD HV hd he_even hne hχ hcs hχ0 hL hK
  -- the abstract completion
  set R : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => specRSq_52s (sgL_52s f χ a) k l
  set q : (Fin d → ℤ) → ℝ := fun m => Kc ^ 2 * (1 + ‖latticePt d a m‖) ^ (-Mx)
  set ρt : (Fin d → ℤ) → ℝ := fun m => rhoSq A (latticePt d a m)
  have hR0 : ∀ k l, 0 ≤ R k l := fun k l => by
    simp only [R, specRSq_52s]
    exact div_nonneg (sq_nonneg _) (mul_pos (hv k) (hv l)).le
  have hRq : ∀ k l, R k l ≤ q (l - k) := by
    intro k l
    have hvp : 0 < specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l := mul_pos (hv k) (hv l)
    set x := (1 + ‖latticePt d a k - latticePt d a l‖) ^ (-Mx)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg (latticePt d a k - latticePt d a l)]) (by linarith)
    have hxe : x = (1 + ‖latticePt d a (l - k)‖) ^ (-Mx) := by
      simp only [x]; rw [norm_sub_rev, latticePt_sub]
    have hSg := (hKc k l).1
    simp only [R, q, specRSq_52s]
    rw [div_le_iff₀ hvp, ← hxe]
    have hsq : (Kc * x * √(specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l)) ^ 2 =
        Kc ^ 2 * x ^ 2 * (specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l) := by
      rw [mul_pow, mul_pow, sq_sqrt hvp.le]
    have h1 : ‖sgL_52s f χ a k l‖ ^ 2 ≤ Kc ^ 2 * x ^ 2 *
        (specVar_52s (sgL_52s f χ a) k * specVar_52s (sgL_52s f χ a) l) := by
      rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hSg 2
    have h2 : x ^ 2 ≤ x := by nlinarith
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg Kc)
    nlinarith
  have hqs : Summable q := (summable_one_add_norm_lattice (d := d) ha hMxd).mul_left _
  have hρs : Summable ρt := summable_rhoSq_lattice_52x hA ha
  have hloc : ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ N, ∀ k ∈ KN_52s d L K₀ N, ∀ l ∈ KN_52s d L K₀ N,
      ρ ≤ ‖freqPt L k‖ → ‖freqPt L (l - k)‖ ≤ r → |R k l - ρt (l - k)| ≤ η := by
    intro η hη r
    obtain ⟨ρ, hρ⟩ := HLS η hη r
    refine ⟨ρ, fun N k _ l _ hk hlk => ?_⟩
    simp only [R, ρt]
    rw [specRSq_eq_corrSq_52x hcf hlow hup hs HD.f_meas hχ hcs]
    exact hρ _ _ hk hlk
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (KN_52s d L K₀ N).card := by
    obtain ⟨c, hc, hev⟩ := hcard
    filter_upwards [hev] with N hN
    exact Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hN)
  have hmain := avg_complete_tendsto_52x hL (KN_52s d L K₀) R q ρt (fun _ k _ l _ => hR0 k l)
    (fun m => by positivity) hqs (fun _ k _ l _ => hRq k l) hρs.hasSum hloc
    (bad_ratio_KN_52x hd hL hK hcard) hpos
  have h := hmain.const_mul (t 0 ^ 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hpos] with N hN
  have hn : (0 : ℝ) < (KN_52s d L K₀ N).card := by exact_mod_cast hN
  simp only [uW_const_one_52x hone hN t, div_pow, sq_sqrt hn.le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [kappaLat_52x, R, ρt, A]
  ring

end Model2

end GaussianLean.ContPathR52x
