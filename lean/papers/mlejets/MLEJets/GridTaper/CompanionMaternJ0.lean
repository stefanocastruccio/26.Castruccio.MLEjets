import MLEJets.GridTaper.CompanionBridgeJ0
import GaussianLean.PowerTerms.InversePowerJet
import GaussianLean.Lattice.GridGeometry

/-!
# A Matérn witness of the companion model `GridModelPaper` (`J = 0`, `d ≤ 3`)

The companion's Theorem 5(a) for `J = 0` (`grid_pilot_J0_model`) and the bridge `matern_onestep_companion` took the
companion model `GridModelPaper (compDesign …) fC μ e β γ γR` as a hypothesis. Here it is constructed for the
Matérn grid model with known `ν`:

* basis `b₀(ω) = (α₀² + |ω|²)^{-p}`, `p = ν + d/2` (`bM`), estimand `μ₀ = e^{ϑ₀}` (`μM`), so `f = μ₀ b₀` exactly
  and `R̃ = 0`; direction function `e₀ ≡ 1` (`eM`), `β = p`, `γ₀ = 0`, `γ_{J+1} = γR = 2` (`> d/2` iff `d ≤ 3`);
* `assC_bM`: Assumption `ass:C`. The jet bound `‖D^k(b₀ - |ω|^{-2p})‖ ≤ C|ω|^{-2p-2-k}`, `k ≤ 2`, is the library
  radial remainder bound `mwR_symbol` (one term of the expansion of `(A+u)^{-p}`, `A = α₀²`, `u = |ω|²`);
* `assAB_fC`: Assumptions `ass:A`–`ass:B` (`R̃ = 0`);
* `design_compDesign`: the design conditions, for a taper `χ` (`C^∞`, compact support in a cube of side `L` and in
  the domain `D`, `χ(0) ≠ 0`) on the MLE-jets grid `D ∩ hℤ^d`;
* `exists_taper`: such a taper exists (a smooth bump) whenever `D` contains a ball about `0`;
* **`gridModel_matern`**: `GridModelPaper` for the Matérn density;
* **`matern_onestep_companion_unc`**: `matern_onestep` with the companion pilot and no companion hypotheses
  beyond the taper.
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton GaussianLean.MaternKernel Metric

noncomputable section

namespace MLEJets.Bridge.MaternGrid

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d)

/-- The true range `α₀`. -/
def α0 : ℝ := P.η0.ofLp 0

lemma α0_pos : 0 < P.α0 := P.a'_pos.trans (P.mem_H P.η0_mem).1

/-- The companion basis `b₀(ω) = (α₀² + |ω|²)^{-p}`. -/
def bM : Fin 1 → Freq d → ℝ := fun _ ω => maternKernel P.pw P.α0 (WithLp.ofLp ω)

/-- The estimand `μ₀ = e^{ϑ₀}`. -/
def μM : Fin 1 → ℝ := fun _ => exp (P.ϑ0.ofLp 0)

/-- The direction function `e₀ ≡ 1`. -/
def eM : Fin 1 → Freq d → ℝ := fun _ _ => 1

lemma bM_eq (j : Fin 1) (ω : Freq d) : P.bM j ω = (P.α0 ^ 2 + ‖ω‖ ^ 2) ^ (-P.pw) := by
  simp only [bM, maternKernel, MaternKernel.sq_eq_norm, WithLp.toLp_ofLp]

lemma fC_eq (ω : Freq d) : P.fC ω = P.μM 0 * P.bM 0 ω := by
  simp only [fC, maternF, μM, bM, pw, α0]

lemma bM_pos (j : Fin 1) (ω : Freq d) : 0 < P.bM j ω := by
  rw [bM_eq]; have := P.α0_pos; positivity

lemma bM_lo (j : Fin 1) (ω : Freq d) :
    max (P.α0 ^ 2) 1 ^ (-P.pw) * (1 + ‖ω‖) ^ (-(2 * P.pw)) ≤ P.bM j ω := by
  have h := maternKernel_lo (d := d) P.pw_nonneg P.α0_pos (le_of_eq (abs_of_pos P.α0_pos).symm)
    (le_of_eq (abs_of_pos P.α0_pos)) (WithLp.ofLp ω)
  simpa only [bM, WithLp.toLp_ofLp] using h

lemma bM_hi (j : Fin 1) (ω : Freq d) :
    P.bM j ω ≤ (min (P.α0 ^ 2) 1 / 2) ^ (-P.pw) * (1 + ‖ω‖) ^ (-(2 * P.pw)) := by
  have h := maternKernel_hi (d := d) P.pw_nonneg P.α0_pos (le_of_eq (abs_of_pos P.α0_pos).symm) (WithLp.ofLp ω)
  simpa only [bM, WithLp.toLp_ofLp] using h

lemma continuous_bM (j : Fin 1) : Continuous (P.bM j) :=
  (continuous_maternKernel P.pw P.α0_pos.ne').comp (PiLp.continuous_ofLp 2 _)

/-- The remainder of `b₀` after its leading jet term is the library remainder `R₁(p; α₀², |ω|²)`. -/
lemma bM_sub_jet (ω : Freq d) (hω : ω ≠ 0) :
    P.bM 0 ω - ∑ i, (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 i * jetTerm (eM i) (2 * P.pw + (fun _ => (0 : ℝ)) i) ω =
      mwR 1 P.pw (P.α0 ^ 2) (0 + ‖ω‖ ^ 2) := by
  have hn : 0 < ‖ω‖ := norm_pos_iff.2 hω
  rw [Fin.sum_univ_one, Matrix.one_apply_eq, bM_eq]
  simp only [mwR, Finset.sum_range_one, mwc_zero, pow_zero, one_mul, CharP.cast_eq_zero, sub_zero, zero_add,
    jetTerm, eM, add_zero]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  push_cast; ring_nf

/-- **Assumption `ass:C`** for the Matérn basis, with `γ₀ = 0`, `γR = 2`. -/
theorem assC_bM (hd : 0 < d) : AssC P.bM eM P.pw (fun _ => 0) 2 where
  meas j := (P.continuous_bM j).measurable
  bdd := ⟨(P.α0 ^ 2) ^ (-P.pw), fun j ω => by
    rw [abs_of_pos (P.bM_pos j ω), bM_eq]
    exact Real.rpow_le_rpow_of_nonpos (by have := P.α0_pos; positivity) (by nlinarith [norm_nonneg ω])
      (by linarith [P.pw_nonneg])⟩
  even j ω := by simp only [bM, WithLp.ofLp_neg, maternKernel_neg]
  b0_asymp := ⟨_, _, Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _,
    fun ω => ⟨P.bM_lo 0 ω, P.bM_hi 0 ω⟩⟩
  e_cont _ := continuousOn_const
  e_even _ _ := rfl
  e_ne _ := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, one_ne_zero⟩
  e0_pos _ _ := one_pos
  expansion := by
    refine ⟨1, 3 * mwK 1 P.pw (P.α0 ^ 2), fun j => Matrix.one_apply_eq j, fun i j h => ?_, ?_⟩
    · exact absurd h (by rw [Fin.lt_def]; have := i.isLt; have := j.isLt; omega)
    intro j k hk ω hω
    have hj : j = 0 := Fin.ext (by have := j.isLt; simp)
    subst hj
    have H := mwR_symbol (V := Freq d) 1 (s := P.pw) (S := P.pw) (A := P.α0 ^ 2) (B := 0) (R₀ := 1)
      P.pw_nonneg le_rfl le_rfl (by have := P.α0_pos; positivity) le_rfl
      (by have := sq_nonneg P.α0; linarith) (P.bM_sub_jet) k hk ω hω
    convert H using 3
    · push_cast; ring

/-- **Assumptions `ass:A`–`ass:B`** for the Matérn density: `f = μ₀b₀`, `R̃ = 0`. -/
theorem assAB_fC : AssAB P.fC P.bM P.μM P.pw 2 where
  meas := by
    have : P.fC = fun ω => P.μM 0 * P.bM 0 ω := funext P.fC_eq
    rw [this]; exact ((P.continuous_bM 0).const_smul (P.μM 0)).measurable
  asymp := by
    refine ⟨P.μM 0 * max (P.α0 ^ 2) 1 ^ (-P.pw), P.μM 0 * (min (P.α0 ^ 2) 1 / 2) ^ (-P.pw),
      mul_pos (exp_pos _) (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _), fun ω => ?_⟩
    have h0 : 0 < P.μM 0 := exp_pos _
    rw [P.fC_eq, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (P.bM_lo 0 ω) h0.le, mul_le_mul_of_nonneg_left (P.bM_hi 0 ω) h0.le⟩
  rem_bdd := ⟨0, fun ω => by rw [Fin.sum_univ_one, P.fC_eq, sub_self, abs_zero]⟩
  rem_symbol := ⟨0, fun k _ ω _ => by
    have : (fun ω => P.fC ω - ∑ j, P.μM j * P.bM j ω) = fun _ => (0 : ℝ) := by
      funext ω; rw [Fin.sum_univ_one, P.fC_eq, sub_self]
    rw [this]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_succ_const]; simp⟩
  mu0_pos := exp_pos _

/-- The design conditions of the companion on the MLE-jets grid `D ∩ hℤ^d`, for a taper `χ` supported in `D` and in
a cube of side `L`, with `χ(0) ≠ 0`. -/
theorem design_compDesign {L K₀ c : ℝ} {χ : Freq d → ℝ} {b : Fin 1 → Freq d → ℝ} {Dd : Set (Freq d)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridDesignPaper (P.compDesign L K₀ c χ b) where
  L_pos := hL
  K0_pos := hK₀
  c_pos := hc0
  c_lt_one := hc1
  h_pos := P.hh
  h_tendsto := hh0
  chi_smooth := hχs
  chi_compact := hχc
  chi_cube := hcube
  pts_inj := P.hm
  pts_cover N m hm := by
    have h1 : gridPt (P.h N) m ∈ Dd := hχD (subset_tsupport _ hm)
    rw [gridPt, latticePt_eq_smul_zE] at h1
    exact (hgrid N m).1 h1
  chi_hit N := ⟨0, by
    have : gridPt (P.h N) (0 : Fin d → ℤ) = 0 := by ext i; simp [gridPt, latticePt]
    show χ (gridPt (P.h N) 0) ≠ 0
    rwa [this]⟩

/-- **The companion model holds for the Matérn density** (`1 ≤ d ≤ 3`, known `ν`), with the basis `bM`, the
estimand `μ₀ = e^{ϑ₀}`, `e₀ ≡ 1`, `β = ν + d/2`, `γ₀ = 0`, `γR = 2`. -/
theorem gridModel_matern (hd : 1 ≤ d) (hd3 : d ≤ 3) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridModelPaper (P.compDesign L K₀ c χ P.bM) P.fC P.μM eM P.pw (fun _ => 0) 2 where
  design := P.design_compDesign hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  basis := P.assC_bM (by omega)
  density := P.assAB_fC
  d_pos := by omega
  two_beta := by unfold pw; have := P.ν_pos; linarith
  gamma_zero := rfl
  gamma_mono := fun i j h => absurd h (by rw [Fin.lt_def]; have := i.isLt; have := j.isLt; omega)
  gamma_le _ := by positivity
  gammaR := by
    have : (d : ℝ) ≤ 3 := by exact_mod_cast hd3
    linarith

/-- **A taper exists** whenever `D` contains a ball about `0`: a smooth bump of outer radius `r/2`, which lies in the
cube `[-r/2, r/2]^d` of side `r`. -/
theorem exists_taper {Dd : Set (Freq d)} {r : ℝ} (hr : 0 < r) (hB : ball (0 : Freq d) r ⊆ Dd) :
    ∃ χ : Freq d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + r}) ∧ tsupport χ ⊆ Dd ∧ χ 0 ≠ 0 := by
  let φ : ContDiffBump (0 : Freq d) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hrO : φ.rOut = r / 2 := rfl
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, ⟨WithLp.toLp 2 fun _ => -(r / 2), ?_⟩, ?_, ?_⟩
  · rw [φ.tsupport_eq]
    intro x hx i
    have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [mem_closedBall, dist_zero_right] at hx
    rw [Real.norm_eq_abs] at h1
    have := abs_le.1 (h1.trans hx)
    simp only [PiLp.toLp_apply]
    rw [hrO] at this
    constructor <;> linarith [this.1, this.2]
  · rw [φ.tsupport_eq]
    exact (closedBall_subset_ball (by rw [hrO]; linarith)).trans hB
  · rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]; exact one_ne_zero

/-- **`thm:grid`(d) on the Matérn grid model with the companion pilot, unconditionally on the companion side**
(`1 ≤ d ≤ 3`, known `ν`). The pilot is the companion's gridded spectral-moment estimator with the basis
`b₀ = (α₀² + |ω|²)^{-ν-d/2}` and a taper `χ` supported in the domain `D` and in a cube of side `L`, `χ(0) ≠ 0`
(such a `χ` exists when `D` contains a ball about `0`: `exists_taper`). -/
theorem matern_onestep_companion_unc (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 1 1 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ηs : P3Vec 1} (hηs : ηs ∈ P.model.H)
    {L K₀ c : ℝ} {χ : Freq d → ℝ}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) :
    let MM := P.model
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := MM.toAB.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 1) (Fin 1) ℝ) (T : ℕ → Pm.Ω → P3Vec 1),
      (Ihat = (fun n ω => Pm.Info n (P.pilot L K₀ c χ P.bM cD n ω) ηs) ∨
        Ihat = (fun n ω => M'.JwU cD n (P.pilot L K₀ c χ P.bM cD n ω) ηs)) →
      Pm.IsOneStep ηs M'.calUΘ (P.pilot L K₀ c χ P.bM cD) Ihat T →
      ∀ η ∈ MM.H, Pm.Expand T η ∧ ((∀ n, AEMeasurable (T n) (Pm.QM η)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
  P.matern_onestep_companion hd hd3 hN A hDm hDd hDd0 hDf hgrid hh0 nobs hηs
    (P.gridModel_matern hd hd3 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid) (by simp [μM])

end MaternParams

end MLEJets.Bridge.MaternGrid
