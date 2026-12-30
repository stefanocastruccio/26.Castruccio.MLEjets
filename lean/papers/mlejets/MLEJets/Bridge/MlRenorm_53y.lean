import MLEJets.Skeleton.Tools
import AsymptoticStats.Rates.Slutsky
import AsymptoticStats.WeakConvergence
import AsymptoticStats.Efficiency

/-!
# Change of diagonal norming for maximum likelihood expansions

Used for `thm:gdmle`(a) and `thm:gdperiodic` (ML part) in the paper's norming (review items G-1, G-2, P-3).

* `convP_renorm_53y`: if `uₙ - Γₙ⁻¹Zₙ = o_P(1)`, `uₙ = O_P(1)` (coordinates), `Γₙ → Γ` with `det Γ ≠ 0` and
  `ρₙ → 1` coordinatewise, then `ρₙ ⊙ uₙ - Γ⁻¹(ρₙ⁻¹ ⊙ Zₙ) = o_P(1)`.
* `ml_renorm_53y`: for an experiment `E` with a maximiser `uₙ` (local coordinates) expanding as
  `uₙ = Γₙ⁻¹Zₙ + o_P(1)` and attaining the bound at `η₀` (`AttainsAt`), `Γₙ → Γ ≻ 0` and `ρₙ → 1`: in the norming
  `Δ' = Δ/ρ` (so that the local coordinates become `ρ ⊙ u` and the score `ρ⁻¹ ⊙ Z`),
  `ρₙ ⊙ uₙ = Γ⁻¹(ρₙ⁻¹ ⊙ Zₙ) + o_P(1)` and `ρₙ ⊙ uₙ ⇒ N(0,Γ⁻¹)` under `P₀`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.MlRenormR53y

open MeasureTheory Filter Topology Matrix AsymptoticStats ProbabilityTheory

theorem convP_renorm_53y {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {p : ℕ}
    {u Z : ∀ n, Ω n → Fin p → ℝ} {Γn : ℕ → Matrix (Fin p) (Fin p) ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {ρ : ℕ → Fin p → ℝ}
    (hΓ : Tendsto Γn atTop (𝓝 Γ)) (hdet : IsUnit Γ.det) (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (hexp : AsymptoticStats.ConvP P (fun n ω => ‖u n ω - (Γn n)⁻¹ *ᵥ Z n ω‖))
    (hu : ∀ a, AsymptoticStats.BddP P (fun n ω => u n ω a)) :
    AsymptoticStats.ConvP P (fun n ω => ‖(fun a => ρ n a * u n ω a) - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * Z n ω a)‖) := by
  classical
  rw [convP_norm_iff] at hexp ⊢
  intro a
  have hw : ∀ c, ConvP P (fun n ω => u n ω c - ((Γn n)⁻¹ *ᵥ Z n ω) c) := hexp
  have hy : ∀ c, BddP P (fun n ω => ((Γn n)⁻¹ *ᵥ Z n ω) c) := by
    intro c
    refine ((hw c).neg.add_bddP (hu c)).of_abs_le fun n ω => le_of_eq ?_
    congr 1; ring
  have hdetn : ∀ᶠ n in atTop, IsUnit (Γn n).det := by
    have h := ((continuous_id.matrix_det).tendsto Γ).comp hΓ
    have hne : Γ.det ≠ 0 := hdet.ne_zero
    filter_upwards [h.eventually_ne hne] with n hn
    exact isUnit_iff_ne_zero.2 hn
  set coef : ℕ → Fin p → ℝ := fun n c =>
    (if a = c then ρ n a else 0) - ∑ b, Γ⁻¹ a b * (ρ n b)⁻¹ * Γn n b c with hcoef
  have hcoef0 : ∀ c, Tendsto (fun n => coef n c) atTop (𝓝 0) := by
    intro c
    have h1 : Tendsto (fun n => if a = c then ρ n a else 0) atTop (𝓝 (if a = c then (1 : ℝ) else 0)) := by
      split_ifs
      · exact hρ a
      · exact tendsto_const_nhds
    have h2 : Tendsto (fun n => ∑ b, Γ⁻¹ a b * (ρ n b)⁻¹ * Γn n b c) atTop
        (𝓝 (∑ b, Γ⁻¹ a b * (1 : ℝ)⁻¹ * Γ b c)) := by
      refine tendsto_finsetSum _ fun b _ => ?_
      refine (tendsto_const_nhds.mul ((hρ b).inv₀ one_ne_zero)).mul ?_
      exact ((continuous_apply c).comp (continuous_apply b)).continuousAt.tendsto.comp hΓ
    have h3 := h1.sub h2
    have hlim : (if a = c then (1 : ℝ) else 0) - ∑ b, Γ⁻¹ a b * (1 : ℝ)⁻¹ * Γ b c = 0 := by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul Γ hdet) a) c
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [inv_one, mul_one]
      rw [this, sub_self]
    rw [hlim] at h3
    exact h3
  have hρb : ∀ᶠ n in atTop, |ρ n a| ≤ 2 := by
    have := (hρ a).eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    filter_upwards [this] with n hn
    rw [abs_of_pos hn.1]; exact hn.2.le
  have hA : ConvP P (fun n ω => (u n ω a - ((Γn n)⁻¹ *ᵥ Z n ω) a) * ρ n a) :=
    (hw a).mul_bddP (BddP.of_bound 2 (hρb.mono fun n hn => ae_of_all _ fun _ => hn))
  have hB : ConvP P (fun n ω => ∑ c, (coef n c * ((Γn n)⁻¹ *ᵥ Z n ω) c + 0)) :=
    ConvP.sum _ fun c _ => convP_mul_add_of_bddP (hy c) (hcoef0 c) tendsto_const_nhds
  refine (hA.add hB).congr_abs (hdetn.mono fun n hn => ae_of_all _ fun ω => ?_)
  congr 1
  have hZ : Z n ω = Γn n *ᵥ ((Γn n)⁻¹ *ᵥ Z n ω) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hn, Matrix.one_mulVec]
  set y := (Γn n)⁻¹ *ᵥ Z n ω
  simp only [Pi.sub_apply, add_zero, hcoef]
  conv_lhs => rw [hZ]
  simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  ring

open GaussianLean.Skeleton.LK in
/-- **ML expansion and asymptotic normality in a rescaled diagonal norming**; see the module docstring. -/
theorem ml_renorm_53y {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} (E : Exper Ω q N)
    (hP : ∀ n v, IsProbabilityMeasure (E.P n v E.η₀))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (hΓn : Tendsto (fun n => E.Γ n E.η₀) atTop (𝓝 Γ))
    (u : ∀ n, Ω n → Fin q → ℝ) (hm : ∀ n, Measurable (u n))
    (hexp : GaussianLean.Skeleton.LK.ConvP (Pb E E.η₀) (fun n ω => ‖u n ω - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖))
    (hatt : AttainsAt E u E.η₀) :
    letI : ∀ n, IsProbabilityMeasure (Pb E E.η₀ n) := fun n => hP n 0
    AsymptoticStats.ConvP (Pb E E.η₀)
      (fun n ω => ‖(fun a => ρ n a * u n ω a) - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * E.Z n E.η₀ ω a)‖) ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * u n ω a)) atTop id (Pb E E.η₀)
      (multivariateGaussian 0 Γ⁻¹) := by
  have : ∀ n, IsProbabilityMeasure (Pb E E.η₀ n) := fun n => hP n 0
  have hAB := hatt (fun n v => hP n v) (fun n => (hm n).aemeasurable) id Γ strictMono_id hΓn hΓ
  have h0 := hAB 0
  simp only [sub_zero] at h0
  have hdiagT : Tendsto (fun n => diagonal (ρ n)) atTop (𝓝 1) := by
    rw [← Matrix.diagonal_one]
    exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 hρ)
  have hD := AsymptoticStats.TendstoInDistribution.matrix_mulVec_of_tendsto h0 hdiagT
  have hD' : TendstoInDistribution
      (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n)) (WithLp.toLp 2 (u n ω))) atTop
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (id ω)) (Pb E E.η₀)
      (multivariateGaussian 0 Γ⁻¹) := hD
  have e1 : (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n)) (WithLp.toLp 2 (u n ω))) =
      fun n ω => WithLp.toLp 2 (fun a => ρ n a * u n ω a) := by
    funext n ω
    rw [Matrix.toEuclideanCLM_toLp]
    congr 1
    funext a
    simp [Matrix.mulVec_diagonal]
  have e2 : (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) (id ω)) = id := by
    funext ω; simp
  rw [e1, e2] at hD'
  have hdist := hD'
  refine ⟨?_, hdist⟩
  have hu : ∀ a, AsymptoticStats.BddP (Pb E E.η₀) (fun n ω => u n ω a) := by
    intro a
    have hb := AsymptoticStats.bddP_norm_of_tendstoInDistribution h0
    refine hb.of_abs_le fun n ω => ?_
    rw [abs_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (u n ω)) a
  exact convP_renorm_53y (P := Pb E E.η₀) (Z := fun n ω => E.Z n E.η₀ ω) hΓn
    (isUnit_iff_ne_zero.2 hΓ.det_pos.ne') hρ hexp hu

end MLEJets.MlRenormR53y
