import MLEJets.Bridge.P3MaternGrid
import MLEJets.GridTaper.CompanionSlowJ0
import GaussianLean.Tapers.GridSpecCov

/-!
# The companion's spectral-moment pilot as the pilot of the MLE-jets one-step estimator (`J = 0`, Matérn)

The MLE-jets `matern_onestep` (`thm:grid`(d) on the Matérn grid model, `1 ≤ d ≤ 3`) takes a pilot `ûₙ` in the local
scale `Δₙ` of `ϑ = log(C_νφ)`, with `ûₙ = O_P(1)` under `P_{ϑ₀,η₀}` (`P3OP`), that is a statistic of the stage-`n`
data (`IsStageStat`). Here the pilot is the companion's gridded spectral-moment estimator with one basis
function, `ûₙ = Δₙ⁻¹(log μ̂^h_{n,0} - ϑ₀)`, and both hypotheses are proved from the companion's Theorem 5(a)
(`grid_pilot_J0_model`).

* `compDesign`: the companion design on the MLE-jets grid. It has the same mesh `hₙ`, number of points `Nₙ` and
  points `mₙ`; the taper `χ`, the cutoffs and the basis are free.
* `fC`: the true Matérn density `f_{ϑ₀,η₀}` as a function on `Freq d`. `gE_fC`: its even part is itself.
* **`sig_eq_companion`**: the stage-`n` covariance `Σₙ(0,η₀)` of the MLE-jets model (folded form,
  `specCov` of `1_{C_h}(f)_h`) is the companion's grid covariance `D.S f n`
  (`specCov_grid_eq_covMat` + `gridCov_eq_covMat`).
* **`hasLaw_stage`**: under `P_{ϑ₀,η₀}` (`Pm.QM Pm.η0`, an infinite product) the stage-`n` data vector has law
  `N(0, D.S f n)`.
* `normD_inv_eq`: `Δₙ⁻¹ = √(V/2) h^{-d/2}` with `V = |D̄|`.
* **`pilot_OP`**, `pilot_stage`: the two hypotheses on the pilot.
* **`matern_onestep_companion`**: `matern_onestep` with the companion pilot. The pilot hypotheses are gone. What
  remains is the companion model `GridModelPaper` for the Matérn density with `log μ₀ = ϑ₀`, i.e. Assumptions A–C
  for the chosen basis.
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace MLEJets.Bridge.MaternGrid

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d)

/-- The companion design on the MLE-jets grid `hₙ m_{n,j}`. -/
def compDesign (L K₀ c : ℝ) (χ : Freq d → ℝ) (b : Fin 1 → Freq d → ℝ) : GridDesign d 0 where
  L := L
  K₀ := K₀
  c := c
  h := P.h
  n := P.N
  pts := P.m
  χ := χ
  b := b

/-- The true Matérn density `f_{ϑ₀,η₀}` on `Freq d`. -/
def fC : Freq d → ℝ := fun ω => maternF P.ν (P.ϑ0, P.η0) (WithLp.ofLp ω)

lemma gE_fC : CompanionLoc.gE P.fC = maternF P.ν (P.ϑ0, P.η0) := by
  funext y
  have h : maternF P.ν (P.ϑ0, P.η0) (-y) = maternF P.ν (P.ϑ0, P.η0) y := P.evenH _ P.mem0 y
  simp only [CompanionLoc.gE, CompanionLoc.fsym, fC, WithLp.ofLp_neg, h]
  ring

variable {P} {L K₀ c : ℝ} {χ : Freq d → ℝ} {b : Fin 1 → Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ}

/-- **The stage-`n` covariance of the MLE-jets Matérn model is the companion's grid covariance.** -/
theorem sig_eq_companion (M : GridModelPaper (P.compDesign L K₀ c χ b) P.fC μ e β γ γR) (cD : ℝ) (n : ℕ) :
    (P.model.toAB.withJNorm cD).toFoldCov.toCovData.Sig n 0 (P.model.toAB.withJNorm cD).toFoldCov.toCovData.η0 =
      (P.compDesign L K₀ c χ b).S P.fC n := by
  set M' := P.model.toAB.withJNorm cD
  have hF : M'.F n 0 M'.η0 = foldE (P.h n) (CompanionLoc.gE P.fC) := by
    rw [P.gE_fC]
    show foldE (M'.h n) (M'.fθ (M'.ptS n 0 M'.η0)) = _
    rw [M'.ptS_zero_eta0]
    show foldE (P.h n) (P.model.toAB.fθ (P.ϑ0, P.η0)) = _
    rw [P3FoldModelABH.toAB_fθ _ P.model.η0_mem]
    rfl
  show specCov volume (fun j => M'.h n • zE (M'.m n j)) ((Ch (M'.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (M'.F n 0 M'.η0)) = _
  rw [hF]
  show specCov volume (fun j => P.h n • zE (P.m n j)) ((Ch (P.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (foldE (P.h n) (CompanionLoc.gE P.fC))) = _
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (P.hh n) CompanionLoc.dotB_apply (P.m n)
    (M.foldDens_gE (P.hh n) (P.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (M.density.integrable M.two_beta) (P.h n) (P.m n)).symm

/-- **Stage-`n` marginal**: under `P_{ϑ₀,η₀}` of the MLE-jets Matérn model (any atoms), the stage-`n` data vector
has law `N(0, D.S f n)`, the law of the companion's data. -/
theorem hasLaw_stage (M : GridModelPaper (P.compDesign L K₀ c χ b) P.fC μ e β γ γR) (cD : ℝ)
    (A : P3Atoms 1 1 (P.model.toAB.withJNorm cD).toFoldCov.toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (P.model.toAB.withJNorm cD).toFoldCov.toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((P.compDesign L K₀ c χ b).n n))))
      (multivariateGaussian 0 ((P.compDesign L K₀ c χ b).S P.fC n))
      (((P.model.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).η0) := by
  set Dc := (P.model.toAB.withJNorm cD).toFoldCov.toCovData
  have hmeas : Measurable (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  show (Measure.infinitePi fun n => Dc.law n 0 Dc.η0).map
    (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) = _
  have e : (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) =
      (WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ fun ω : Dc.Ω => ω n := rfl
  rw [e, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]
  unfold P3CovData.law
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  have e2 : ((WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ WithLp.ofLp) = id := by
    funext x; simp
  rw [e2, Measure.map_id]
  exact congrArg _ (sig_eq_companion M cD n)

/-- `Δₙ⁻¹ = √(V/2) h^{-d/2}` for the norming `Δ_h = J_h^{-1/2}`, `J_h = V/(2h^d)`, `c_D = V/(2π)^d`. -/
lemma normD_inv_eq {V : ℝ} (hV : 0 < V) (n : ℕ) :
    ((P.model.toAB.withJNorm (V / (2 * π) ^ d)).Δ n 0)⁻¹ =
      (V / 2) ^ ((1 : ℝ) / 2) * (P.h n ^ ((d : ℝ) / 2))⁻¹ := by
  have hJ := P.Jmat_eq_paper V n 0 0
  have hh := P.hh n
  have hpos : 0 < V / (2 * P.h n ^ d) := by positivity
  show (P.model.toAB.normD (V / (2 * π) ^ d) n 0)⁻¹ = _
  unfold P3FoldModelAB.normD
  rw [hJ, ite_eq_left_of_eq_true _ _ (eq_true hpos), ← Real.rpow_neg hpos.le, neg_div, neg_neg,
    show V / (2 * P.h n ^ d) = (V / 2) / P.h n ^ d by field_simp,
    Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  ring_nf

/-- The companion's spectral-moment pilot in the local scale of `ϑ`: `ûₙ = Δₙ⁻¹(log μ̂^h_{n,0} - ϑ₀)`. -/
def pilot (P : MaternParams d) (L K₀ c : ℝ) (χ : Freq d → ℝ) (b : Fin 1 → Freq d → ℝ) (cD : ℝ) :
    ℕ → (∀ n, Fin (P.N n) → ℝ) → P3Vec 1 := fun n ω =>
  WithLp.toLp 2 fun _ => ((P.model.toAB.withJNorm cD).Δ n 0)⁻¹ *
    (Real.log ((P.compDesign L K₀ c χ b).est n (ω n) 0) - P.ϑ0.ofLp 0)

/-- The pilot is a statistic of the stage-`n` data. -/
lemma pilot_stage (cD : ℝ) :
    (P.model.toAB.withJNorm cD).toFoldCov.toCovData.IsStageStat (P.pilot L K₀ c χ b cD) :=
  fun n ω ω' h => by simp only [pilot, h]

/-- **The pilot is `O_P(1)` under `P_{ϑ₀,η₀}`**, by the companion's Theorem 5(a) for `J = 0`
(`grid_pilot_J0_model`), when `log μ₀ = ϑ₀`. -/
theorem pilot_OP (M : GridModelPaper (P.compDesign L K₀ c χ b) P.fC μ e β γ γR)
    (hμ : Real.log (μ 0) = P.ϑ0.ofLp 0) {V : ℝ} (hV : 0 < V)
    (A : P3Atoms 1 1 (P.model.toAB.withJNorm (V / (2 * π) ^ d)).toFoldCov.toCovData.N) :
    P3OP (((P.model.toAB.withJNorm (V / (2 * π) ^ d)).toFoldCov.toCovData.toModel A).QM
        ((P.model.toAB.withJNorm (V / (2 * π) ^ d)).toFoldCov.toCovData.toModel A).η0)
      (P.pilot L K₀ c χ b (V / (2 * π) ^ d)) := by
  set Pm := (P.model.toAB.withJNorm (V / (2 * π) ^ d)).toFoldCov.toCovData.toModel A
  have hOP := grid_pilot_J0_model (P.compDesign L K₀ c χ b) P.fC μ e β γ γR M
    (Ω := fun _ => Pm.Ω) (P := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((P.compDesign L K₀ c χ b).n N))))
    (fun N => hasLaw_stage M (V / (2 * π) ^ d) A N)
  set κ := (V / 2) ^ ((1 : ℝ) / 2)
  have hκ : 0 < κ := by positivity
  intro ε hε
  obtain ⟨M0, hM0⟩ := hOP (ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨κ * M0, hM0.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  intro ω hω0
  have hω : κ * M0 < ‖P.pilot L K₀ c χ b (V / (2 * π) ^ d) n ω‖ := hω0
  rw [norm_eq_abs_coord] at hω
  simp only [pilot, normD_inv_eq hV, ← hμ] at hω
  show M0 * ‖(1 : ℕ → ℝ) n‖ < ‖((P.compDesign L K₀ c χ b).h n ^ ((d : ℝ) / 2))⁻¹ *
    (Real.log ((P.compDesign L K₀ c χ b).est n (ω n) 0) - Real.log (μ 0))‖
  rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
  rw [mul_assoc, abs_mul, abs_of_pos hκ] at hω
  exact lt_of_mul_lt_mul_left hω hκ.le

/-- **`thm:grid`(d) on the Matérn grid model with the companion pilot** (`1 ≤ d ≤ 3`, known `ν`). The pilot is the
companion's gridded spectral-moment estimator with one basis function, in the local scale of `ϑ = log(C_νφ)`.
The one-step estimator `T`, with the observed or the Whittle information at a range `α* ∈ H`, satisfies the
efficient expansion and `⇒ N(0,1)` under every true range `α ∈ H`.

`matern_onestep` needed `P3OP` and `IsStageStat` for its pilot. Here both are proved (`pilot_OP`, `pilot_stage`).
What remains on the companion side is the companion model `M` for the Matérn density with `log μ₀ = ϑ₀`, i.e. the
taper and design conditions and Assumptions A–C for the chosen basis `b₀`. -/
theorem matern_onestep_companion (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 1 1 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ηs : P3Vec 1} (hηs : ηs ∈ P.model.H)
    (M : GridModelPaper (P.compDesign L K₀ c χ b) P.fC μ e β γ γR)
    (hμ : Real.log (μ 0) = P.ϑ0.ofLp 0) :
    let MM := P.model
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := MM.toAB.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 1) (Fin 1) ℝ) (T : ℕ → Pm.Ω → P3Vec 1),
      (Ihat = (fun n ω => Pm.Info n (P.pilot L K₀ c χ b cD n ω) ηs) ∨
        Ihat = (fun n ω => M'.JwU cD n (P.pilot L K₀ c χ b cD n ω) ηs)) →
      Pm.IsOneStep ηs M'.calUΘ (P.pilot L K₀ c χ b cD) Ihat T →
      ∀ η ∈ MM.H, Pm.Expand T η ∧ ((∀ n, AEMeasurable (T n) (Pm.QM η)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  intro MM cD M' Pm Ihat T hI hT
  exact P.matern_onestep hd hd3 hN A hDm hDd hDd0 hDf hgrid hh0 nobs hηs (P.pilot L K₀ c χ b cD) Ihat T
    (pilot_OP M hμ hDd0 _) (pilot_stage cD) hI hT

end MaternParams

end MLEJets.Bridge.MaternGrid
