import MLEJets.Bridge.P3L2RepFold
import MLEJets.Bridge.P3ChristDesignGrid
import GaussianLean.Matrices.PosDefFactor
import GaussianLean.Lattice.GridGeometry

/-!
# The Christoffel bound `Π(x,x) ≤ C₀` for the `L²(C_h)` representation of Part 3 (FinRep fix, step 0 closed)

For the model of Assumptions A–B on the grid design `x_s = h m_s ∈ D` (bounded `D`, `|D̄| > 0`) and Assumption B's
`ω`-gradient bound at `θ₀`, `P3FoldModelAB.l2Rep_chrW_bounded` gives one `C₀` with
`Π_n(x,x) = ∑ᵢφᵢ(x)² ≤ C₀` for every `n`, every `x ∈ C_h × {0,1}` and every whitening factor `W` (`WWᵀ = Σₙ(0)`):
`l2Rep_chrW_le` reduces it to `F₀(ω)|p(ω)|² ≤ C₀` over `∫_{C_h}F₀|p|² ≤ 1`, which is `lem:christoffel`
(`pc_facts_ii_foldE`) once `p = ∑ₛaₛe^{i⟨x_s,·⟩}` is written as `trigPoly` on the image of the (injective) design and
the integral as `gridNorm`. A factor exists (`exists_factor_of_posDef` from `pd`); `P3FoldModelAB.l2RepStd` is the
representation with that factor. No hypothesis remains beyond the model, the design domain and (B) at `θ₀`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- a factor `W` with `WWᵀ = Σₙ(0,η₀)` -/
noncomputable def sqrtW (n : ℕ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  (exists_factor_of_posDef _ (M.toFoldCov.pd n 0 M.toFoldCov.η0)).choose

lemma sqrtW_unit (n : ℕ) : IsUnit (M.sqrtW n).det :=
  (exists_factor_of_posDef _ (M.toFoldCov.pd n 0 M.toFoldCov.η0)).choose_spec.1

lemma sqrtW_mul (n : ℕ) : M.sqrtW n * (M.sqrtW n)ᵀ = M.toFoldCov.Sig n 0 M.toFoldCov.η0 :=
  (exists_factor_of_posDef _ (M.toFoldCov.pd n 0 M.toFoldCov.η0)).choose_spec.2

/-- **The `L²(C_h)` representation with the standard factor** (no side condition left). -/
noncomputable def l2RepStd (Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) :
    L2Rep q (P3Vec r) M.N (E × Fin 2) :=
  M.l2Rep M.sqrtW M.sqrtW_unit M.sqrtW_mul Dr D2r Me ρ

lemma x_injective (n : ℕ) : Function.Injective (M.toFoldCov.x n) := fun i j hij => by
  have hh := (M.hh n).ne'
  simp only [P3FoldModelAB.toFoldCov] at hij
  have h2 := smul_right_injective _ hh hij
  refine M.hm n (funext fun k => ?_)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v k) h2
  simpa [GaussianLean.Poisson.zE] using this

lemma F_zero_eq (n : ℕ) (ω : E) :
    M.toFoldCov.F n 0 M.toFoldCov.η0 ω = foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω := by
  show foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) ω = _
  rw [M.ptS_zero_eta0]

/-- **`Π(x,x) ≤ C₀` for the `L²(C_h)` representation** (`lem:pc-facts`(ii) / `lem:christoffel` in the form used in
the proof of `lem:pc-local`): one `C₀` for all `n`, `x` and every factor `W` of `Σₙ(0)`. -/
theorem l2Rep_chrW_bounded {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (W : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (hW : ∀ n, IsUnit (W n).det)
      (hWW : ∀ n, W n * (W n)ᵀ = M.toFoldCov.Sig n 0 M.toFoldCov.η0) Dr D2r Me ρ n x,
      chrW ((M.l2Rep W hW hWW Dr D2r Me ρ).φ n) x ≤ C₀ := by
  obtain ⟨C₀, hC₀, hb⟩ := (pc_facts_ii_foldE M.hAB.c_pos (M.hAB.lo _ M.mem0) (M.hAB.hi _ M.mem0) M.hAB.s_gt hAω
    (M.fθ_meas _ M.mem0) hfω hfω' hDd hDd0).1
  refine ⟨C₀, hC₀, fun W hW hWW Dr D2r Me ρ n x => ?_⟩
  obtain ⟨ω, ε⟩ := x
  refine P3FoldCov.l2Rep_chrW_le (C := M.toFoldCov) n ω ε (fun a ha => ?_)
  set T : Finset E := Finset.univ.image (M.toFoldCov.x n)
  set a' : E → ℂ := fun t => ∑ s, if M.toFoldCov.x n s = t then (a s : ℂ) else 0
  have hinj := M.x_injective n
  have hp : ∀ ω, trigPoly T a' ω =
      ∑ s, (a s : ℂ) * Complex.exp ((⟪M.toFoldCov.x n s, ω⟫_ℝ : ℂ) * Complex.I) := by
    intro ω
    unfold trigPoly
    rw [Finset.sum_image (fun i _ j _ h => hinj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [a', hinj.eq_iff, wave]
  have hT : ∀ t ∈ T, t ∈ Dd ∧ ∃ k : Fin d → ℤ, t = latticePt d (M.h n) k := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hgrid n s, M.m n s, (latticePt_eq_smul_zE _ _).symm⟩
  have hpc : Continuous fun ω => trigPoly T a' ω := by
    unfold trigPoly wave; fun_prop
  have hbd : ∀ ω, ‖‖trigPoly T a' ω‖ ^ 2‖ ≤ (∑ s, |a s|) ^ 2 := by
    intro ω
    rw [hp, norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hint : Integrable (fun ω => M.toFoldCov.F n 0 M.toFoldCov.η0 ω * ‖trigPoly T a' ω‖ ^ 2)
      (volume.restrict (Ch (M.h n))) :=
    (M.toFoldCov.F_int n 0 M.toFoldCov.η0).mul_bdd (hpc.norm.pow 2).aestronglyMeasurable (ae_of_all _ hbd)
  have hN : gridNorm (fun h => foldE h (M.fθ (M.ϑ0, M.η0))) (M.h n) (trigPoly T a') ≤ ENNReal.ofReal 1 := by
    unfold gridNorm
    calc ∫⁻ ω in Ch (M.h n), ‖trigPoly T a' ω‖ₑ ^ 2 * ENNReal.ofReal (foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω)
        = ∫⁻ ω in Ch (M.h n), ENNReal.ofReal (M.toFoldCov.F n 0 M.toFoldCov.η0 ω * ‖trigPoly T a' ω‖ ^ 2) := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_mul (M.F_zero_pos n ω).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
            M.F_zero_eq, mul_comm]
      _ = ENNReal.ofReal (∫ ω in Ch (M.h n), M.toFoldCov.F n 0 M.toFoldCov.η0 ω * ‖trigPoly T a' ω‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun ω => mul_nonneg (M.F_zero_pos n ω).le (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hp]; exact ha
  have := hb (M.h n) (M.hh n) (M.hh1 n) T hT a' 1 zero_le_one hN ω
  rw [M.F_zero_eq, ← hp]
  simpa using this

/-- `Π(x,x) ≤ C₀` for `l2RepStd`. -/
theorem l2RepStd_chrW_bounded {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Dr D2r Me ρ n x, chrW ((M.l2RepStd Dr D2r Me ρ).φ n) x ≤ C₀ := by
  obtain ⟨C₀, hC₀, hb⟩ := M.l2Rep_chrW_bounded hDd hDd0 hgrid hAω hfω hfω'
  exact ⟨C₀, hC₀, fun Dr D2r Me ρ n x => hb _ _ _ Dr D2r Me ρ n x⟩

end P3FoldModelAB

end MLEJets.Bridge
