import MLEJets.Bridge.P3MaternInfoSAll
import MLEJets.Bridge.GridMaternNuisBand
import MLEJets.Bridge.GridThmGridPaperFinal_51m

/-!
# `cor:matern`(b),(c) with `ν` unknown (`d ≥ 4`): the unknown-smoothness one-step on the TRUE (unclipped) model

The earlier Matérn instances `matern_onestepS_d4_all` / `_d5_all` (P3MaternInfoSAll) are stated on the clipped
`centModel` (the review gap G-1 of thm:grid: the clipped one-step estimator is not the paper's). Here the
paper-level unclipped theorem `grid_paper_F_unknown_onestep_U_whittle_51m` (bundle `thm_grid_paper_final_51m`) is
instantiated for the Matérn jet with the range as a jet coordinate, `log f = τ - β log(a + |ω|²)` (`matL`,
`ϑ = (τ, a, β)`, `a = α²`, `β = ν + d/2`), `d ≥ 4`, with no nuisance (a trivial nuisance `P3Vec 0`, `H = {0}`).

* `mU4 τl τu βl a₀ β₀ = matU a₀ β₀ ∩ {τl < τ < τu, βl < β}`: the paper's `Θ'` (bounded `τ`, `β ≥ βl > d/2`,
  needed by `ass:K`(i)); open, convex, contains `ϑ₀`.
* **`matAssHS`**: Assumption H (trivially, `∂_η = 0`) with E, F (`matern_assE`, `matern_assF`) on `mU4`;
* **`matCentAssKi`**: `ass:K`(i) for `matL` on `mU4` (uniform ellipticity from `nL_ellip_unif` over
  `a ∈ [a₀/2, 2a₀]`, `C¹` in `ω`, the gradient bounds with `γ_a = 2`);
* **`matern_d4_onestep_U_51q`** (`d = 4`, `Γ = gamma4 ρ₀`), **`matern_d5_onestep_U_51q`** (`d ≥ 5`,
  `Γ = gramLim d β₀`): one step from any `O_P(1)` stage-statistic pilot, `Î` the exact or the Whittle information,
  efficient (`Expand`, `⇒ N(0, Γ⁻¹)`), on the true Gaussian likelihood.
* **`matern_d4_coverage_U_51q`**, **`matern_d5_coverage_U_51q`**: standard errors from the information at the
  estimate, nominal coverage.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge MLEJets.Bridge.MaternInfoS MLEJets.Bridge.MaternNuisD3

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- The paper's `Θ'` for the `(τ, a, β)` jet. -/
def mU4 (τl τu βl a₀ β₀ : ℝ) : Set (Jet 1) := matU a₀ β₀ ∩ {x | τl < x.1 ∧ x.1 < τu ∧ βl < x.2.2}

lemma mU4_isOpen (τl τu βl a₀ β₀ : ℝ) : IsOpen (mU4 τl τu βl a₀ β₀) := by
  refine (matU_isOpen a₀ β₀).inter ?_
  have c1 : Continuous fun x : Jet 1 => x.1 := continuous_fst
  have c2 : Continuous fun x : Jet 1 => x.2.2 := continuous_snd.snd
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter (isOpen_lt continuous_const c2))

lemma mU4_convex (τl τu βl a₀ β₀ : ℝ) : Convex ℝ (mU4 τl τu βl a₀ β₀) := by
  refine (matU_convex a₀ β₀).inter ?_
  have h1 : Convex ℝ {x : Jet 1 | τl < x.1} :=
    convex_halfSpace_gt (f := fun x : Jet 1 => x.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ τl
  have h2 : Convex ℝ {x : Jet 1 | x.1 < τu} :=
    convex_halfSpace_lt (f := fun x : Jet 1 => x.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ τu
  have h3 : Convex ℝ {x : Jet 1 | βl < x.2.2} :=
    convex_halfSpace_gt (f := fun x : Jet 1 => x.2.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ βl
  have := h1.inter (h2.inter h3)
  simpa [Set.ofPred_and] using this

lemma mU4_mem {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (h1 : τl < τ₀) (h2 : τ₀ < τu) (h3 : βl < β₀) :
    matX0 τ₀ a₀ β₀ ∈ mU4 τl τu βl a₀ β₀ :=
  ⟨matX0_mem ha, h1, h2, h3⟩

lemma mU4_sub (τl τu βl a₀ β₀ : ℝ) : mU4 τl τu βl a₀ β₀ ⊆ matU a₀ β₀ := inter_subset_left

/-- The Matérn `(τ,a,β)` jet with a trivial nuisance. -/
def matLN (_ : P3Vec 0) (x : Jet 1) (ω : Fin d → ℝ) : ℝ := matL x ω

/-- **Assumption H (trivial nuisance) for the Matérn `(τ,a,β)` jet on `mU4`**. -/
theorem matAssHS (hd : 4 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : (d : ℝ) < 2 * β₀) :
    AssHS (matLN (d := d)) (matX0 τ₀ a₀ β₀) (mU4 τl τu βl a₀ β₀) (fun _ => (2 : ℝ)) {0} univ 0 d 0
      (fun _ _ _ => 0) (fun _ _ _ _ => 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  H_compact := isCompact_singleton
  H_sub := subset_univ _
  η0_mem := rfl
  γ'_gt := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  CN_nonneg := le_rfl
  C2 ω := by
    have h := ((matern_assF (τ₀ := τ₀) hd ha).smooth ω).mono (mU4_sub τl τu βl a₀ β₀)
    exact h.comp contDiffOn_fst (fun z hz => hz.1)
  hasDeriv_L x _ e _ ω := hasFDerivAt_const _ _
  hasDeriv_pd x _ e _ v ω := by
    show HasFDerivAt (fun _ : P3Vec 0 => pd (matL (d := d)) x v ω) 0 e
    exact hasFDerivAt_const _ _
  bd_L _ _ _ _ _ := by simp
  bd_tau _ _ _ _ _ := by simp
  bd_th _ _ _ _ _ _ := by simp
  bd_be _ _ _ _ _ := by simp
  E _ _ := AssE.mono (matern_assE ha hβ) (mU4_sub τl τu βl a₀ β₀)
  F _ _ := AssF.mono (matern_assF hd ha) (mU4_sub τl τu βl a₀ β₀)
  logScale _ _ x ω := matL_logScale x ω

lemma matL_eq_nL (x : Jet 1) (ω : Fin d → ℝ) :
    matL x ω = nL (d := d) (WithLp.toLp 2 (fun _ => x.2.1 0)) (x.1, (0 : Fin 0 → ℝ), x.2.2) ω := rfl

/-- **`ass:K`(i) for the Matérn `(τ,a,β)` jet on `mU4`** (constants uniform in `ϑ ∈ mU4`). -/
theorem matCentAssKi {τl τu βl a₀ β₀ : ℝ} (ha : 0 < a₀) (hβl : (d : ℝ) < 2 * βl) :
    centAssKi (matL (d := d)) (mU4 τl τu βl a₀ β₀) (fun _ => (2 : ℝ)) := by
  have ham : 0 < a₀ / 2 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβl0 : 0 < βl := by linarith
  set am := a₀ / 2
  set K₀ := 2 * (1 + 1 / am) with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  set K₁ := 2 * (1 + 1 / (1 : ℝ))
  have hx_a : ∀ x ∈ mU4 τl τu βl a₀ β₀, am < x.2.1 0 ∧ x.2.1 0 < 2 * a₀ := fun x hx => matU_a hx.1
  have hx_b : ∀ x ∈ mU4 τl τu βl a₀ β₀, βl < x.2.2 ∧ x.2.2 < β₀ + 1 :=
    fun x hx => ⟨hx.2.2.2, (hx.1.2.2).2⟩
  have hxB : ∀ x ∈ mU4 τl τu βl a₀ β₀, (x.1, (0 : Fin 0 → ℝ), x.2.2) ∈ nBox τl τu βl (β₀ + 1) :=
    fun x hx => ⟨⟨hx.2.1, hx.2.2.1⟩, mem_univ _, (hx_b x hx).1, (hx_b x hx).2⟩
  refine ⟨⟨βl, by linarith, fun x hx => (hx_b x hx).1.le⟩, ?_, ?_, ?_⟩
  · obtain ⟨c, C, hc, hcC⟩ := nL_ellip_unif (d := d) (τl := τl) (τu := τu) (βl := βl) (βu := β₀ + 1) ham
      (by simp only [am]; linarith : am ≤ 2 * a₀) hβl0
    refine ⟨c, C, hc, fun x hx ω => ?_⟩
    rw [matL_eq_nL]
    exact hcC _ (hx_a x hx).1.le (hx_a x hx).2.le _ (hxB x hx) ω
  · intro x hx
    have hapos : 0 < x.2.1 0 := ham.trans (hx_a x hx).1
    have hpos : ∀ ω : Fin d → ℝ, x.2.1 0 + nsq ω ≠ 0 := fun ω => by linarith [nsq_nonneg ω]
    have hlog : ContDiff ℝ 1 fun ω : Fin d → ℝ => Real.log (x.2.1 0 + nsq ω) :=
      (contDiff_const.add contDiff_nsq).log hpos
    refine ⟨contDiff_const.sub (contDiff_const.mul hlog), ?_, fun j => ?_, ?_⟩
    · have : pd (matL (d := d)) x eTau = fun _ => 1 := funext fun ω => pd_matL_tau x ω
      rw [this]; exact contDiff_const
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have : pd (matL (d := d)) x (eTh 0) = fun ω => -x.2.2 * (x.2.1 0 + nsq ω)⁻¹ :=
        funext fun ω => pd_matL_th x ω
      rw [this]; exact contDiff_const.mul ((contDiff_const.add contDiff_nsq).inv hpos)
    · have : pd (matL (d := d)) x eBe = fun ω => -Real.log (x.2.1 0 + nsq ω) := funext fun ω => pd_matL_be x ω
      rw [this]; exact hlog.neg
  · set B := |βl| + |β₀ + 1|
    refine ⟨2 * B * K₀ * (1 + K₀) + 2 * K₀ + 2 * K₁, fun x hx ω => ?_⟩
    have hapos : 0 < x.2.1 0 := ham.trans (hx_a x hx).1
    set a := x.2.1 0 with hadef
    have hn := nsq_nonneg ω
    have hp : 0 < a + nsq ω := by linarith
    have hpm : 0 < am + nsq ω := by linarith
    have hw1 := Partials19b.wEnv_nonneg 1 ω
    have hw2 := Partials19b.wEnv_nonneg 2 ω
    have hs := eNorm_nonneg ω
    have hinv : (a + nsq ω)⁻¹ ≤ (am + nsq ω)⁻¹ := inv_anti₀ hpm (by linarith [(hx_a x hx).1])
    have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω :=
      (mul_le_mul_of_nonneg_left hinv hs).trans (mul_inv_le_wEnv_one ham ω)
    have e2 : (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 2 ω := hinv.trans (inv_le_wEnv_two ham ω)
    have e3 : Partials19b.eNorm ω * (1 + nsq ω)⁻¹ ≤ K₁ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one one_pos ω
    have hb : |x.2.2| ≤ B := by
      have := hx_b x hx
      simp only [B]; rw [abs_le]; constructor <;> cases abs_cases βl <;> cases abs_cases (β₀ + 1) <;> linarith
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hb
    have hC0 : 0 ≤ 2 * B * K₀ * (1 + K₀) := by positivity
    have hinv0 : 0 ≤ (a + nsq ω)⁻¹ := (inv_pos.2 hp).le
    refine ⟨?_, fun j => ?_, ?_⟩
    · -- `|∇_ω log f| ≤ C w₁`
      have hD : HasDerivAt (fun r => x.1 - x.2.2 * Real.log (a + r)) (-(x.2.2 * (1 / (a + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul x.2.2 |>.const_sub x.1
        simpa using this
      have hfun : matL (d := d) x = fun ω => (fun r => x.1 - x.2.2 * Real.log (a + r)) (nsq ω) := rfl
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h1 : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω ≤ 2 * B * (K₀ * Partials19b.wEnv 1 ω) := by
        have : 2 * (|x.2.2| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω = 2 * |x.2.2| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
        rw [this]; exact mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      have : 2 * B * (K₀ * Partials19b.wEnv 1 ω) ≤ (2 * B * K₀ * (1 + K₀) + 2 * K₀ + 2 * K₁) * Partials19b.wEnv 1 ω := by
        have : 0 ≤ (2 * B * K₀ * K₀ + 2 * K₀ + 2 * K₁) * Partials19b.wEnv 1 ω := by positivity
        nlinarith
      exact h1.trans this
    · -- `|∇_ω ∂_a log f| ≤ C w₂ w₁`
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have h0 : HasDerivAt (fun r => a + r) 1 (nsq ω) := (hasDerivAt_id' (nsq ω)).const_add a
      have hD : HasDerivAt (fun r => -x.2.2 * (a + r)⁻¹) (-x.2.2 * (-1 / (a + nsq ω) ^ 2)) (nsq ω) :=
        (h0.inv hp.ne').const_mul (-x.2.2)
      have hfun : pd (matL (d := d)) x (eTh 0) = fun ω => (fun r => -x.2.2 * (a + r)⁻¹) (nsq ω) :=
        funext fun ω => pd_matL_th x ω
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have heq : 2 * |-x.2.2 * (-1 / (a + nsq ω) ^ 2)| * Partials19b.eNorm ω =
          2 * |x.2.2| * ((a + nsq ω)⁻¹ * (Partials19b.eNorm ω * (a + nsq ω)⁻¹)) := by
        rw [show -x.2.2 * (-1 / (a + nsq ω) ^ 2) = x.2.2 * ((a + nsq ω)⁻¹ * (a + nsq ω)⁻¹) by
          rw [div_eq_mul_inv, pow_two, mul_inv]; ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (a + nsq ω)⁻¹ * (a + nsq ω)⁻¹)]
        ring
      rw [heq]
      have h2 : (a + nsq ω)⁻¹ * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) ≤ (K₀ * Partials19b.wEnv 2 ω) * (K₀ * Partials19b.wEnv 1 ω) :=
        mul_le_mul e2 e1 (by positivity) (by positivity)
      have h3 : 2 * |x.2.2| * ((a + nsq ω)⁻¹ * (Partials19b.eNorm ω * (a + nsq ω)⁻¹)) ≤
          2 * B * ((K₀ * Partials19b.wEnv 2 ω) * (K₀ * Partials19b.wEnv 1 ω)) :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      have h4 : 2 * B * ((K₀ * Partials19b.wEnv 2 ω) * (K₀ * Partials19b.wEnv 1 ω)) ≤
          (2 * B * K₀ * (1 + K₀) + 2 * K₀ + 2 * K₁) * (Partials19b.wEnv 2 ω * Partials19b.wEnv 1 ω) := by
        have : 0 ≤ (2 * B * K₀ + 2 * K₀ + 2 * K₁) * (Partials19b.wEnv 2 ω * Partials19b.wEnv 1 ω) := by positivity
        nlinarith
      exact h3.trans h4
    · -- `|∇_ω (∂_β log f + log(1+|ω|²))| ≤ C w₁`
      have hp1 : 0 < 1 + nsq ω := by linarith
      have hD : HasDerivAt (fun r => -Real.log (a + r) + Real.log (1 + r))
          (-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)) (nsq ω) := by
        have h1 := ((hasDerivAt_id' (nsq ω)).const_add a).log hp.ne'
        have h2 := ((hasDerivAt_id' (nsq ω)).const_add 1).log hp1.ne'
        exact h1.neg.add h2
      have hfun : (fun ω => pd (matL (d := d)) x eBe ω + Real.log (1 + nsq ω)) =
          fun ω => (fun r => -Real.log (a + r) + Real.log (1 + r)) (nsq ω) :=
        funext fun ω => by rw [pd_matL_be]
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have habs : |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| ≤ (a + nsq ω)⁻¹ + (1 + nsq ω)⁻¹ := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_neg, one_div, one_div, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 hp1)]
      have h1 : 2 * |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| * Partials19b.eNorm ω ≤
          2 * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) + 2 * (Partials19b.eNorm ω * (1 + nsq ω)⁻¹) := by
        have := mul_le_mul_of_nonneg_right habs hs
        nlinarith
      have : 0 ≤ 2 * B * K₀ * (1 + K₀) * Partials19b.wEnv 1 ω := by positivity
      nlinarith

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: one step on the true model** (`grid_paper_F_unknown_onestep_U_whittle_51m` for the Matérn `(τ,a,β)` jet): from any `O_P(1)` stage-statistic pilot, `Î` exact or Whittle, efficient with `Γ = gamma4 ρ₀`. -/
theorem matern_d4_onestep_U_51q {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀) (hβl : ((4 : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A) :=
  grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: one step on the true model**, `Γ = gramLim d β₀` (the normalised Gram matrix of `thm:gammaS`). -/
theorem matern_d5_onestep_U_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀) (hβl : ((d : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := d) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ).F 0 (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A) :=
  grid_paper_F_unknown_onestep_U_whittle_51m (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: standard errors from the information at the estimate** (nominal coverage). -/
theorem matern_d4_coverage_U_51q {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀) (hβl : ((4 : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (Set.mem_singleton 0)) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_coverage_U_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A) :=
  grid_paper_F_unknown_coverage_U_51m (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: standard errors from the information at the estimate** (nominal coverage). -/
theorem matern_d5_coverage_U_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀) (hβl : ((d : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := d) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ).F 0 (Set.mem_singleton 0)) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown_coverage_U_51m (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A) :=
  grid_paper_F_unknown_coverage_U_51m (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := d) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(b), `d = 4`, `ν` unknown: information and the minimax bound** (`grid_paper_F_unknown` for the Matérn `(τ,a,β)` jet): `Δ_hĨ_hΔ_h → gamma4 ρ₀`, `Δ_h(I_h - Ĩ_h)Δ_h → 0`, and `LamMinimaxAt` (no estimator does better). Its third conjunct (clipped one step) is superseded by `matern_d4_onestep_U_51q`; the first two involve only `u = 0` objects and local alternatives (review M1). -/
theorem matern_d4_infoLam_51q {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((4 : ℕ) : ℝ) < 2 * β₀) (hβl : ((4 : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCov (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (Set.mem_singleton 0)) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A) :=
  grid_paper_F_unknown (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (le_refl 4) ha hβ (fun hs hpos hT a b => (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.limit hs hpos hT a b) hh htend) (gammaS_b_d4_full (τ₀ := τ₀) hDd0 (by exact_mod_cast hβ) ha).2.2.2.2.2.1.posDef A

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(c), `d ≥ 5`, `ν` unknown: information (`Γ = gramLim d β₀`) and the minimax bound**. -/
theorem matern_d5_infoLam_51q (hd5 : 5 ≤ d) {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀) (hβ : ((d : ℕ) : ℝ) < 2 * β₀) (hβl : ((d : ℕ) : ℝ) < 2 * βl)
    (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EE)} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCov (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := d) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ).F 0 (Set.mem_singleton 0)) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    type_of% (grid_paper_F_unknown (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A) :=
  grid_paper_F_unknown (matAssHS (d := d) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (by omega : 4 ≤ d) ha hβ) (mU4_isOpen τl τu βl a₀ β₀) (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (Set.mem_singleton 0) (matern_hG_seq_all (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ hDd0 hh hh1 htend) (matern_hG2 (τ₀ := τ₀) (by omega : 4 ≤ d) ha hβ (fun hs hpos hT a b => (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.limit hs hpos hT a b) hh htend) (gammaS_b_d5_full (τ₀ := τ₀) hd5 hDd0 hβ ha).2.2.2.2.2.posDef A

end MLEJets.Bridge.MaternD4U

namespace MLEJets.Bridge.MaternD4U

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b MLEJets.Bridge MLEJets.Bridge.MaternInfoS

/-- **`cor:matern`(b), `ν` unknown, `d = 4`: the best possible variance of `α²` is `16π²/{|D|β²log(1/h)}`**: in the
model of `matern_d4_onestep_U_51q` / `matern_d4_infoLam_51q` (norming `Δ_h = diag(Ĩ_h)^{-1/2}`, limit
`Γ = gamma4 ρ₀`), the efficient variance of the `α²` coordinate in raw units, `Δ_{h,α²}²(Γ⁻¹)_{α²α²}`, divided by
`16π²/{|D̄|β₀²log(1/h)}`, tends to `1`. -/
theorem matern_d4_alpha2_bound {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (hβ : (4 : ℝ) < 2 * β₀)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDd0 : 0 < (volume (closure Dd)).toReal)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h n 1 ^ 2 * (gamma4 (rho0 4 β₀))⁻¹ 1 1 /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2 * Real.log (1 / h n)))) atTop (𝓝 1) := by
  set V := (volume (closure Dd)).toReal
  obtain ⟨-, -, -, -, -, -, hρ, hsharp⟩ := gammaS_b_d4_full (Dv := V) (τ₀ := τ₀) hDd0 hβ ha
  have hinv := (gamma4_inv hρ).2
  have htend' : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hh⟩
  have hs := (hsharp h hh htend').inv₀ one_ne_zero
  rw [inv_one] at hs
  refine hs.congr fun n => ?_
  have hJ := p3JmatS_matL (d := 4) le_rfl (τ₀ := τ₀) ha (by exact_mod_cast hβ) hh V n 1 1
  simp only [p3JmatS, Matrix.of_apply] at hJ
  have hD : centDelta Dd (matL (d := 4)) (matX0 τ₀ a₀ β₀) h n 1 = (Jh 4 V a₀ β₀ (h n) 1 1) ^ (-(1 : ℝ) / 2) := by
    unfold centDelta; rw [hJ]
  have hJ0 : 0 ≤ Jh 4 V a₀ β₀ (h n) 1 1 := by
    rw [← hJ]
    have : 0 ≤ ∫ ω in gridCube (d := 4) (h n) 0, centSym (matL (d := 4)) (matX0 τ₀ a₀ β₀) (h n) 1 ω *
        centSym (matL (d := 4)) (matX0 τ₀ a₀ β₀) (h n) 1 ω :=
      setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun ω => mul_self_nonneg _) |>.trans_eq' rfl
    have := pi_pos
    positivity
  have hsq : (Jh 4 V a₀ β₀ (h n) 1 1 ^ (-(1 : ℝ) / 2)) ^ 2 = (Jh 4 V a₀ β₀ (h n) 1 1)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0,
      show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [hD, hsq, hinv]
  rw [inv_div, div_div_eq_mul_div, mul_one]
  ring

end MLEJets.Bridge.MaternD4U
