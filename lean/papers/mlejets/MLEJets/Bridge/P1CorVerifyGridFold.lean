import MLEJets.Bridge.P1CorVerifyA
import MLEJets.Bridge.P3InfoUpperConcrete
import MLEJets.GridTaper.CompanionLoc
import GaussianLean.Tapers.GridSpecCov
import MLEJets.GridTaper.FarBlockGrid
import MLEJets.GridTaper.PcLower

/-!
# `cor:verify`(c), first step: the Part 1 model on a full grid is the folded Part 3 model

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.243-262): on grids the Part 1 covariance is the Part 3 one
(Poisson folding, `eq:form`). This file identifies the covariance matrices.

General:
* `specCov_euclid_eq_covMat`: `Σ[g ∘ ofLp]` on `x_i = h m_i` equals the dot-product `covMat` of `g` (change of
  variables `ℝ^d ≅ EuclideanSpace`).
* `specCov_grid_fold`: if `g` is a folding density (`FoldDens`), then `Σ[g] = Σ[1_{C_h} g_h]` on the grid. This is
  folding (`specCov_grid_eq_covMat`).
* `FoldDens.of_le`: `0 ≤ g ≤ C f`, measurable and even, gives `FoldDens h g` from `FoldDens h f`.
* `foldE_sub`, `specCov_grid_fold_sub`: the same identity for a signed `g = g₁ - g₂`.

Paper-specific (`P1ScoreFamily`):
* **`P1ScoreFamily.Sig_grid_fold`**, **`P1ScoreFamily.dSig_grid_fold`**: on a grid design `x_j = h m_j`, when the
  base density `f₀` folds (`FoldDens`), `Σₙ = Σ[1_{C_h}(f₀)_h]` and `Σ'_{n,a} = Σ[1_{C_h}(s_af₀)_h]`. These are the
  `hSig`, `hdSig` inputs of `P3_thm_info_concrete_upper`. For `dSig_grid_fold` the folding of `s_af₀` follows from
  that of `f₀`, since `|s_a| ≤ C_ℓ`.
* **`P1ScoreFamily.Iθ_grid_fold`**: `I_{n,ab} = ½tr(Σ_h⁻¹Σ'_{h,a}Σ_h⁻¹Σ'_{h,b})` with the folded matrices.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section General

/-- `Σ[g ∘ ofLp]` on `x_i = h m_i` is the dot-product `covMat` of `g` on `t_i = h m_i ∈ ℝ^d`. -/
lemma specCov_euclid_eq_covMat {n : ℕ} (g : (Fin d → ℝ) → ℝ) (h : ℝ) (m : Fin n → Fin d → ℤ) :
    specCov volume (fun i => h • zE (m i)) (fun ω : E => g (WithLp.ofLp ω)) =
      covMat volume (Microergodic.CompanionLoc.dotB d) (fun i => h • intVec (m i)) g := by
  ext i j
  simp only [specCov, covMat, Matrix.of_apply]
  rw [← (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  congr 1; funext ω
  rw [mul_comm, Microergodic.CompanionLoc.dotB_apply, PiLp.inner_apply]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [zE, zvec, intVec, mul_comm]

/-- **Folding on a grid**: `Σ[g] = Σ[1_{C_h}g_h]` at the points `h m_i`. -/
theorem specCov_grid_fold {n : ℕ} {h : ℝ} (hh : 0 < h) (m : Fin n → Fin d → ℤ) {g : (Fin d → ℝ) → ℝ}
    (hg : FoldDens h g) :
    specCov volume (fun i => h • zE (m i)) (fun ω : E => g (WithLp.ofLp ω)) =
      specCov volume (fun i => h • zE (m i)) ((Ch h : Set E).indicator (foldE h g)) := by
  rw [specCov_euclid_eq_covMat, specCov_grid_eq_covMat (Microergodic.CompanionLoc.dotB d) hh
    Microergodic.CompanionLoc.dotB_apply m hg]

/-- A nonnegative, even, measurable `g ≤ Cf` folds whenever `f` does. -/
theorem foldDens_of_le {h : ℝ} {f g : (Fin d → ℝ) → ℝ} (hf : FoldDens h f) {C : ℝ} (hgm : Measurable g)
    (hg0 : ∀ ω, 0 ≤ g ω) (hgC : ∀ ω, g ω ≤ C * f ω) (hge : ∀ ω, g (-ω) = g ω) : FoldDens h g := by
  have hsum : ∀ ω, Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) := fun ω =>
    Summable.of_nonneg_of_le (fun q => hg0 _) (fun q => hgC _) ((hf.summable ω).mul_left C)
  refine ⟨?_, hgm, hg0, hge, hsum, ?_⟩
  · refine (hf.integrable.const_mul C).mono' hgm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]; exact hgC ω
  · refine (hf.intFold.const_mul C).mono' (measurable_foldSum hgm h).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h0 : 0 ≤ foldSum h g ω := tsum_nonneg fun q => hg0 _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    show ∑' q, g _ ≤ C * ∑' q, f _
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun q => hgC _) (hsum ω) ((hf.summable ω).mul_left C)

lemma foldE_sub {h : ℝ} {g₁ g₂ : (Fin d → ℝ) → ℝ} (h₁ : FoldDens h g₁) (h₂ : FoldDens h g₂) (ω : E) :
    foldE h (fun v => g₁ v - g₂ v) ω = foldE h g₁ ω - foldE h g₂ ω :=
  (h₁.summable _).tsum_sub (h₂.summable _)

/-- **Folding on a grid, signed densities**: `Σ[g₁ - g₂] = Σ[1_{C_h}(g₁ - g₂)_h]`. -/
theorem specCov_grid_fold_sub {n : ℕ} {h : ℝ} (hh : 0 < h) (m : Fin n → Fin d → ℤ) {g₁ g₂ : (Fin d → ℝ) → ℝ}
    (h₁ : FoldDens h g₁) (h₂ : FoldDens h g₂) :
    specCov volume (fun i => h • zE (m i)) (fun ω : E => g₁ (WithLp.ofLp ω) - g₂ (WithLp.ofLp ω)) =
      specCov volume (fun i => h • zE (m i)) ((Ch h : Set E).indicator (foldE h (fun v => g₁ v - g₂ v))) := by
  have hi : ∀ g : (Fin d → ℝ) → ℝ, Integrable g → Integrable fun ω : E => g (WithLp.ofLp ω) := fun g hg =>
    (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_of_integrable hg
  have hI : ∀ g : (Fin d → ℝ) → ℝ, FoldDens h g → Integrable ((Ch h : Set E).indicator (foldE h g)) :=
    fun g hg => hg.integrableOn_foldE.integrable_indicator (measurableSet_Ch h)
  rw [specCov_sub' _ (hi _ h₁.integrable) (hi _ h₂.integrable), specCov_grid_fold hh m h₁,
    specCov_grid_fold hh m h₂, ← specCov_sub' _ (hI _ h₁) (hI _ h₂)]
  congr 1; funext ω
  by_cases hω : ω ∈ (Ch h : Set E)
  · simp only [indicator_of_mem hω, foldE_sub h₁ h₂ ω]
  · simp only [indicator_of_notMem hω, sub_zero]

end General

/-! ### The Part 1 model on a grid -/

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

/-- The base density in coordinates `ℝ^d`. -/
noncomputable def f0R (v : Fin d → ℝ) : ℝ := Real.exp (P.ℓ P.θ0 P.η0 (WithLp.toLp 2 v))

/-- `s_a f₀` in coordinates `ℝ^d`. -/
noncomputable def g0R (a : Fin q) (v : Fin d → ℝ) : ℝ := P.sc a (WithLp.toLp 2 v) * P.f0R v

lemma sc_le_Cℓ (a : Fin q) (ω : E) : |P.sc a ω| ≤ P.Cℓ :=
  (P.sc_abs_le a ω).trans (mul_le_of_le_one_right P.Cℓ_nonneg (wN_le_one (P.γ_nonneg a) _))

/-- `(s_a + C_ℓ)f₀` folds if `f₀` does. -/
lemma foldDens_shift {h : ℝ} (hf : FoldDens h P.f0R) (a : Fin q) :
    FoldDens h (fun v => (P.sc a (WithLp.toLp 2 v) + P.Cℓ) * P.f0R v) := by
  have hm : Measurable fun v : Fin d → ℝ => WithLp.toLp 2 v := (PiLp.continuous_toLp 2 _).measurable
  refine foldDens_of_le hf (C := 2 * P.Cℓ) (((P.sc_meas a).comp hm).add_const _ |>.mul hf.measurable)
    (fun v => mul_nonneg (by linarith [(abs_le.1 (P.sc_le_Cℓ a (WithLp.toLp 2 v))).1])
      (Real.exp_pos _).le) (fun v => ?_) (fun v => ?_)
  · have h1 := (abs_le.1 (P.sc_le_Cℓ a (WithLp.toLp 2 v))).2
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have e : (WithLp.toLp 2 (-v) : E) = -WithLp.toLp 2 v := rfl
    simp only [f0R, e, P.sc_even, P.even]

/-- `C_ℓ f₀` folds if `f₀` does. -/
lemma foldDens_const {h : ℝ} (hf : FoldDens h P.f0R) : FoldDens h (fun v => P.Cℓ * P.f0R v) :=
  foldDens_of_le hf (C := P.Cℓ) (hf.measurable.const_mul _) (fun v => mul_nonneg P.Cℓ_nonneg (hf.nonneg v))
    (fun v => le_rfl) (fun v => by rw [hf.even])

/-- **`hSig` on grids**: at grid points `x_j = h m_j`, `Σₙ(0,η₀) = Σ[1_{C_h}(f₀)_h]`. -/
theorem Sig_grid_fold (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin q → ℝ) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (m : ∀ n, Fin (K n) → Fin d → ℤ) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hf : ∀ n, FoldDens (h n) P.f0R) (n : ℕ) :
    (P.cov K x Δ).Sig n 0 P.η0 = specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) P.f0R)) := by
  have e : (P.cov K x Δ).Sig n 0 P.η0 = specCov volume (x n) (fun ω : E => P.f0R (WithLp.ofLp ω)) := by
    show specCov volume (x n) (fun ω => Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) 0) P.η0 ω)) = _
    rw [p3Loc_zero]; rfl
  rw [e, hxm n]
  exact specCov_grid_fold (hh n) (m n) (hf n)

/-- **`hdSig` on grids**: at grid points `x_j = h m_j`, `Σ'_{n,a} = Σ[s_af₀] = Σ[1_{C_h}(s_af₀)_h]`. -/
theorem dSig_grid_fold (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (m : ∀ n, Fin (K n) → Fin d → ℤ) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hf : ∀ n, FoldDens (h n) P.f0R) (n : ℕ) (a : Fin q) :
    (P.cov K x one).dSigE (P.DrE one) n P.η0 a =
      specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) (P.g0R a))) := by
  have e1 : (P.cov K x one).dSigE (P.DrE one) n P.η0 a = specCov volume (x n)
      (fun ω : E => (fun v => (P.sc a (WithLp.toLp 2 v) + P.Cℓ) * P.f0R v) (WithLp.ofLp ω) -
        (fun v => P.Cℓ * P.f0R v) (WithLp.ofLp ω)) := by
    show specCov volume (x n) (fun ω => P.DrE one n 0 P.η0 ω (Pi.single a 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)) = _
    congr 1; funext ω
    rw [P.DrE_one_truth]
    simp only [f0R, WithLp.toLp_ofLp]; ring
  have e2 : (fun v => (fun v => (P.sc a (WithLp.toLp 2 v) + P.Cℓ) * P.f0R v) v -
      (fun v => P.Cℓ * P.f0R v) v) = P.g0R a := by
    funext v; simp only [g0R]; ring
  rw [e1, hxm n, specCov_grid_fold_sub (hh n) (m n) (P.foldDens_shift (hf n) a) (P.foldDens_const (hf n)), e2]

/-- **The information on a grid, folded form**: `I_{n,ab} = ½tr(Σ_h⁻¹Σ'_{h,a}Σ_h⁻¹Σ'_{h,b})` with
`Σ_h = Σ[1_{C_h}(f₀)_h]`, `Σ'_{h,a} = Σ[1_{C_h}(s_af₀)_h]`, the Part 3 (folded, `eq:form`) matrices. -/
theorem Iθ_grid_fold (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (m : ∀ n, Fin (K n) → Fin d → ℤ) (hxm : ∀ n, x n = fun j => h n • zE (m n j))
    (hf : ∀ n, FoldDens (h n) P.f0R) (n : ℕ) (a b : Fin q) :
    P.Iθ K x hx n a b =
      ((specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) P.f0R)))⁻¹ *
        specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) (P.g0R a))) *
        (specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) P.f0R)))⁻¹ *
        specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) (P.g0R b)))).trace / 2 := by
  show (((P.cov K x one).Sig n 0 P.η0)⁻¹ * (P.cov K x one).dSigE (P.DrE one) n P.η0 a *
    ((P.cov K x one).Sig n 0 P.η0)⁻¹ * (P.cov K x one).dSigE (P.DrE one) n P.η0 b).trace / 2 = _
  rw [P.Sig_grid_fold K x one hh m hxm hf n, P.dSig_grid_fold K x hh m hxm hf n a,
    P.dSig_grid_fold K x hh m hxm hf n b]
  rfl

/-- **`f₀` folds** on every mesh `0 < h ≤ 1`: from `ass:ellip` (`c₀(1+|ω|)^{-s} ≤ f₀ ≤ C₀(1+|ω|)^{-s}`, `s > d`)
and the evenness of `f₀` (`foldDens_of_bounds`, after `|·|_∞ ≤ |·|₂ ≤ (1+d)|·|_∞`). -/
theorem foldDens_f0R {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : FoldDens h P.f0R := by
  have hs0 : 0 ≤ P.s := le_trans (Nat.cast_nonneg d) P.s_gt.le
  refine MLEJets.FarGrid.foldDens_of_bounds (c := P.c0 * (1 + d) ^ (-P.s)) (C := P.C0) (by
    have := P.c0_pos; positivity) (fun η => ?_) (fun η => ?_) P.s_gt
    (Real.measurable_exp.comp ((P.meas _ _).comp (PiLp.continuous_toLp 2 _).measurable)) (fun η => ?_) hh hh1
  · set ω : E := WithLp.toLp 2 η
    have hlo : (1 + d : ℝ) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s) ≤ (1 + ‖ω‖) ^ (-P.s) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have := Microergodic.CompanionLoc.norm_toLp_le η
      nlinarith [norm_nonneg η, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have := P.lo ω
    calc P.c0 * (1 + d) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s) = P.c0 * ((1 + d : ℝ) ^ (-P.s) * (1 + ‖η‖) ^ (-P.s)) := by
          ring
      _ ≤ P.c0 * (1 + ‖ω‖) ^ (-P.s) := mul_le_mul_of_nonneg_left hlo P.c0_pos.le
      _ ≤ P.f0R η := this
  · set ω : E := WithLp.toLp 2 η
    have hup : (1 + ‖ω‖) ^ (-P.s) ≤ (1 + ‖η‖) ^ (-P.s) := by
      have : ‖η‖ ≤ ‖ω‖ := by simpa [ω] using MLEJets.PcLower.norm_ofLp_le ω
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hC : 0 ≤ P.C0 := by
      have h0 := (P.lo 0).trans (P.hi 0)
      rw [norm_zero, add_zero, Real.one_rpow, mul_one, mul_one] at h0
      linarith [P.c0_pos]
    exact (P.hi ω).trans (mul_le_mul_of_nonneg_left hup hC)
  · have e : (WithLp.toLp 2 (-η) : E) = -WithLp.toLp 2 η := rfl
    simp only [f0R, e, P.even]

/-- **The information on a grid, folded form, from the paper's assumptions**: on a grid design `x_j = h m_j` with
mesh `0 < h ≤ 1`, `I_{n,ab} = ½tr(Σ_h⁻¹Σ'_{h,a}Σ_h⁻¹Σ'_{h,b})`, `Σ_h = Σ[1_{C_h}(f₀)_h]`, `Σ'_{h,a} = Σ[1_{C_h}(s_af₀)_h]`
(no folding hypothesis: `foldDens_f0R`). -/
theorem Iθ_grid_fold' (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (m : ∀ n, Fin (K n) → Fin d → ℤ)
    (hxm : ∀ n, x n = fun j => h n • zE (m n j)) (n : ℕ) (a b : Fin q) :
    P.Iθ K x hx n a b =
      ((specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) P.f0R)))⁻¹ *
        specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) (P.g0R a))) *
        (specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) P.f0R)))⁻¹ *
        specCov volume (x n) ((Ch (h n) : Set E).indicator (foldE (h n) (P.g0R b)))).trace / 2 :=
  P.Iθ_grid_fold K x hx hh m hxm (fun n => P.foldDens_f0R (hh n) (hh1 n)) n a b

end P1ScoreFamily

end MLEJets.Bridge
