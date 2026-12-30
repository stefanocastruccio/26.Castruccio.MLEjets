import MLEJets.Bridge.VerKnown_56b
import MLEJets.LowerTraceLink

/-!
# `pa-lem:verify`: (P) and (K) under `ass:ident`, and `ass:info ⇒ (i)-(iii)`
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric Matrix ProbabilityTheory
open GaussianLean.Skeleton.LK (EigBdd quad HypP cubeHull quad_le_of_psd_unit_diag)
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- With the smoothness known, `f_{θ,η} ≤ Cf₀` on `U × H'`; in particular `f_{θ,η}` is integrable. -/
theorem ScoreFam_56b.KnownB_56b.int {P : ScoreFam_56b q N d} {γ : Fin q → ℝ} (hB : P.KnownB_56b γ) {θ : Fin q → ℝ}
    (hθ : θ ∈ P.U) : Integrable (P.f θ P.η0) := by
  obtain ⟨R2, hR2, hUb⟩ := P.U_bound
  have hC0 := P.C_nonneg
  set K := ∑ _a : Fin q, R2 * P.C
  refine (P.f0_int.const_mul (Real.exp K)).mono' (P.f_meas hθ P.η0_mem).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (P.f_pos _ _ _)]
  have hw1 : ∀ a, (1 + ‖ω‖) ^ (-γ a) ≤ 1 := fun a =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hB.γ_nonneg a])
  have h1 := mv_theta_56b (F := fun v e => P.ℓ v e ω) P.U_open P.H'_open P.U_convex (P.C2 ω) P.θ0_mem hθ P.η0_mem
    (B := fun _ => P.C) (fun v hv a => (hB.b1 v hv _ P.η0_mem a ω).trans (mul_le_of_le_one_right hC0 (hw1 a)))
  have h2 : P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω ≤ K := (le_abs_self _).trans (h1.trans (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (hUb θ hθ a) hC0))
  unfold ScoreFam_56b.f
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

/-- `KL(P_{θ,η₀} ‖ P_{θ',η₀})` for the data on the design. -/
def klD_56b (P : ScoreFam_56b q N d) {n : ℕ} (t : Fin n → E) (θ θ' : Fin q → ℝ) : ℝ :=
  (InformationTheory.klDiv (multivariateGaussian 0 (specCov volume t (P.f θ P.η0)))
    (multivariateGaussian 0 (specCov volume t (P.f θ' P.η0)))).toReal

/-- **`pa-lem:verify`, (P) and (K)** (known smoothness): under `ass:ident` (`Θ` compact, a neighbourhood of `ϑ₀`, contained in
the interior of a compact convex `Θ₁ ⊆ U`; `H` compact convex; `KL(P_{ϑ,η₀} ‖ P₀) ≥ c|Δ⁻¹(ϑ-ϑ₀)|² - C` on `Θ`), (P) holds
with `Uₙ = Δ⁻¹(Θ-ϑ₀)`, `𝒰ₙ = Δ⁻¹(Θ₁-ϑ₀)`, `H`, any closed nonempty `H₁ ⊆ H`, and (K) holds in both directions. `hF1` is
(F1), the conclusion of `verify_known_56b`. -/
theorem verify_PK_56b [Nontrivial E] [FiniteDimensional ℝ N] (P : ScoreFam_56b q N d) {γ : Fin q → ℝ}
    (hB : P.KnownB_56b γ) {t : ∀ n : ℕ, Fin n → E} (ht : ∀ n, Function.Injective (t n)) {Δ : ℕ → Fin q → ℝ}
    (hΔ0 : ∀ᶠ n in atTop, ∀ a, 0 < Δ n a) (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    {Θ Θ₁ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘ1 : Θ ⊆ interior Θ₁) (hΘ1v : Convex ℝ Θ₁)
    (hΘ1U : Θ₁ ⊆ P.U) {H H₁ : Set N} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη0 : P.η0 ∈ H) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (hKL : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      c * ‖fun a => (θ a - P.θ0 a) / Δ n a‖ ^ 2 - C ≤ klD_56b P (t n) θ P.θ0)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hF1 : F1_56b (P.f P.θ0 P.η0) t (P.rb (fun n => locK_56b P.θ0 (Δ n)) P.η0)
      (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ P.U}) H c₁ C₁) :
    HypP (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ Θ}) (fun n => {u | locK_56b P.θ0 (Δ n) u ∈ Θ₁}) H H₁ P.η0 ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ {u | locK_56b P.θ0 (Δ n) u ∈ Θ},
      c * ‖u‖ ^ 2 - C ≤ klD_56b P (t n) (locK_56b P.θ0 (Δ n) u) P.θ0 ∧
      c * ‖u‖ ^ 2 - C ≤ klD_56b P (t n) P.θ0 (locK_56b P.θ0 (Δ n) u) := by
  have hΘ1n : Θ₁ ∈ 𝓝 P.θ0 := mem_of_superset hΘ (hΘ1.trans interior_subset)
  refine ⟨⟨fun n => ?_, fun T => ballsK_56b hΘ1n hΔt T, fun T => ballsK_56b hΘ hΔt T, ?_, hHc, hHv, hη0,
    Set.Nonempty.intrinsicInterior hHv ⟨_, hη0⟩, hH₁, hH₁c, hH₁n⟩, ?_⟩
  · intro u hu v hv a b ha hb hab
    have e : locK_56b P.θ0 (Δ n) (a • u + b • v) = a • locK_56b P.θ0 (Δ n) u + b • locK_56b P.θ0 (Δ n) v := by
      funext i
      simp only [locK_56b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(P.θ0 i)) * hab
    show locK_56b P.θ0 (Δ n) (a • u + b • v) ∈ Θ₁
    rw [e]; exact hΘ1v hu hv ha hb hab
  · -- the cubes
    obtain ⟨ε, hε, hth⟩ := hΘc.exists_thickening_subset_open isOpen_interior hΘ1
    have h : ∀ᶠ n in atTop, ∀ a, |Δ n a| < ε / 2 := by
      rw [eventually_all]
      intro a
      have h1 : Tendsto (fun n => |Δ n a|) atTop (𝓝 0) := by simpa using (hΔt a).abs
      exact h1.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h] with n hn x hx
    obtain ⟨k, hk, y, hy, hky⟩ := hx
    show locK_56b P.θ0 (Δ n) x ∈ Θ₁
    refine interior_subset (hth (mem_thickening_iff.2 ⟨_, hy, ?_⟩))
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_) (half_lt_self hε)
    have h1 : |x a - y a| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hk a).1, (hk a).2, (hky a).1, (hky a).2]
    show ‖(P.θ0 a + Δ n a * x a) - (P.θ0 a + Δ n a * y a)‖ ≤ ε / 2
    rw [Real.norm_eq_abs, show (P.θ0 a + Δ n a * x a) - (P.θ0 a + Δ n a * y a) = Δ n a * (x a - y a) by ring, abs_mul]
    calc _ ≤ |Δ n a| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (hn a).le
  · obtain ⟨c, C, hc, hkl⟩ := hKL
    set C1 := max C₁ c₁
    obtain ⟨ρ, hρ, hcmp⟩ := kl_compare_56b hc₁ (le_max_right C₁ c₁)
    refine ⟨min c (ρ * c), |C| + ρ * |C|, lt_min hc (mul_pos hρ hc), ?_⟩
    filter_upwards [hkl, hΔ0, hF1] with n h1 h2 h3 u hu
    set θ := locK_56b P.θ0 (Δ n) u with hθ
    have hθΘ : θ ∈ Θ := hu
    have hθU : θ ∈ P.U := hΘ1U (interior_subset (hΘ1 hθΘ))
    have h4 := h1 θ hθΘ
    have e : (fun a => (θ a - P.θ0 a) / Δ n a) = u := by
      funext a; simp only [hθ, locK_56b]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (h2 a).ne']
    rw [e] at h4
    obtain ⟨hS, -⟩ := h3 u hθU P.η0 hη0
    have hI1 := hB.int hθU
    have hev : ∀ θ ∈ P.U, ∀ ω, P.f θ P.η0 (-ω) = P.f θ P.η0 ω := fun θ hθ ω => by
      unfold ScoreFam_56b.f; rw [P.even _ hθ _ P.η0_mem]
    have h5 : ρ * klD_56b P (t n) θ P.θ0 ≤ klD_56b P (t n) P.θ0 θ := by
      refine hcmp (specCov_posDef (ht n) P.f0_int (P.f_pos _ _)) (specCov_posDef (ht n) hI1 (P.f_pos _ _)) fun x => ?_
      have hq := fun (C' : ℝ) (hC' : 0 ≤ C') (hS' : SpecIn_56b (P.f P.θ0 P.η0) (t n)
          (P.rb (fun n => locK_56b P.θ0 (Δ n)) P.η0 n u P.η0) c₁ C') =>
        spec_quad_56b P.f0_int hI1 (P.f_pos _ _) (fun ω => (P.f_pos _ _ ω).le) (hev _ P.θ0_mem) (hev _ hθU) (t n)
          (fun ω => by
            unfold ScoreFam_56b.rb
            rw [add_sub_cancel, div_mul_cancel₀ _ (P.f_pos _ _ ω).ne']) hc₁.le hC' hS' x
      refine hq _ (hc₁.le.trans (le_max_right _ _)) fun a => ⟨(hS a).1, (hS a).2.trans ?_⟩
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
    have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have hCa := le_abs_self C
    have hρC : 0 ≤ ρ * |C| := by positivity
    constructor
    · have := mul_le_mul_of_nonneg_right (min_le_left c (ρ * c)) hu2
      linarith
    · refine le_trans ?_ h5
      have h6 := mul_le_mul_of_nonneg_left h4 hρ.le
      have h7 := mul_le_mul_of_nonneg_right (min_le_right c (ρ * c)) hu2
      have h8 := mul_le_mul_of_nonneg_left hCa hρ.le
      have h9 := abs_nonneg C
      nlinarith

/-! ### `ass:info` -/

/-- The information matrix is positive semidefinite. -/
theorem infoMat_psd_56b {f₀ : E → ℝ} (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω) {s : Fin q → E → ℝ}
    {n : ℕ} {t : Fin n → E} (ht : Function.Injective t) :
    (infoMat_56b f₀ s t).PosSemidef := by
  set S := specCov volume t f₀
  have hS : S.PosDef := specCov_posDef ht hI hpos
  set T : Fin q → Matrix (Fin n) (Fin n) ℝ := fun a => specCov volume t (fun ω => s a ω * f₀ ω)
  have hcyc : ∀ a b, (S⁻¹ * T a * S⁻¹ * T b).trace = (S⁻¹ * T b * S⁻¹ * T a).trace := fun a b => by
    rw [Matrix.mul_assoc (S⁻¹ * T a), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [infoMat_56b, conjTranspose_apply, of_apply, star_trivial]
    rw [hcyc]
  · set Tx : Matrix (Fin n) (Fin n) ℝ := ∑ a, x a • T a
    have hTx : Txᵀ = Tx := by
      simp only [Tx, transpose_sum, transpose_smul]
      exact Finset.sum_congr rfl fun a _ => by rw [show (T a)ᵀ = T a from specCov_symm _ _]
    have h := GaussianLean.trace_inv_mul_inv_self_nonneg S Tx hS hTx
    have e : star x ⬝ᵥ (infoMat_56b f₀ s t *ᵥ x) = (1 / 2) * (S⁻¹ * Tx * S⁻¹ * Tx).trace := by
      simp only [Tx, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, dotProduct, mulVec, star_trivial, infoMat_56b, of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      first
        | (rw [hcyc]; ring)
        | ring
    rw [e]; positivity

/-- **`ass:info ⇒` (i), (ii)** for `Δ = diag(I_n)^{-1/2}`, for any envelope integrals `J_{n,a} → ∞`. -/
theorem info_gen_56b {I : ℕ → Matrix (Fin q) (Fin q) ℝ} (hpsd : ∀ n, (I n).PosSemidef) {J : ℕ → Fin q → ℝ}
    (hJ : ∀ a, Tendsto (fun n => J n a) atTop atTop) (h1 : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, c * J n a ≤ I n a a)
    (h2 : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : Fin q → ℝ,
      c * (x ⬝ᵥ x) ≤ quad (diagonal (fun a => 1 / √(I n a a)) * I n * diagonal (fun a => 1 / √(I n a a))) x) :
    (∀ᶠ n in atTop, ∀ a, 0 < 1 / √(I n a a)) ∧
    EigBdd (fun n => diagonal (fun a => 1 / √(I n a a)) * I n * diagonal (fun a => 1 / √(I n a a))) ∧
    (∀ a, Tendsto (fun n => 1 / √(I n a a)) atTop (𝓝 0)) ∧
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop, ∀ a, (1 / √(I n a a)) ^ 2 * J n a ≤ C := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨c2, hc2, h2⟩ := h2
  have hJ1 : ∀ᶠ n in atTop, ∀ a, 0 < J n a := by
    rw [eventually_all]; exact fun a => (hJ a).eventually_gt_atTop 0
  have hIp : ∀ᶠ n in atTop, ∀ a, 0 < I n a a := by
    filter_upwards [h1, hJ1] with n h3 h4 a using lt_of_lt_of_le (mul_pos hc (h4 a)) (h3 a)
  refine ⟨hIp.mono fun n hn a => one_div_pos.2 (Real.sqrt_pos.2 (hn a)), ⟨c2, q, hc2, ?_⟩, fun a => ?_, 1 / c, by positivity, ?_⟩
  · filter_upwards [h2, hIp] with n h3 h4 x
    refine ⟨h3 x, quad_le_of_psd_unit_diag ?_ (fun a => ?_) x⟩
    · have := (hpsd n).mul_mul_conjTranspose_same (diagonal fun a => 1 / √(I n a a))
      simpa [diagonal_conjTranspose] using this
    · rw [mul_diagonal, diagonal_mul]
      have := Real.sq_sqrt (h4 a).le
      have h5 : √(I n a a) ≠ 0 := (Real.sqrt_pos.2 (h4 a)).ne'
      field_simp
      exact this.symm
  · have h3 : Tendsto (fun n => I n a a) atTop atTop :=
      tendsto_atTop_mono' _ (h1.mono fun n hn => hn a) ((hJ a).const_mul_atTop hc)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h3)
  · filter_upwards [h1, hIp] with n h3 h4 a
    rw [div_pow, Real.sq_sqrt (h4 a).le, one_pow, one_div_mul_eq_div, div_le_div_iff₀ (h4 a) hc]
    linarith [h3 a]

/-- `∫_{|ω|≤n^{1/d}}w_γ² → ∞` for `0 ≤ γ ≤ d/2`. -/
theorem env_tendsto_56b [Nontrivial E] {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) :
    Tendsto (fun n : ℕ => ∫ ω in closedBall (0 : E) ((n : ℝ) ^ (1 / (d : ℝ))), ((1 + ‖ω‖) ^ (-γ)) ^ 2) atTop atTop := by
  have hd : (0 : ℝ) < d := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    rw [finrank_euclideanSpace_fin] at this; exact_mod_cast this
  have hR : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hd)).comp tendsto_natCast_atTop_atTop
  have hg := GaussianLean.tendsto_integral_ball_wpow_atTop (volume : Measure E) hγ (by rw [finrank_euclideanSpace_fin]; exact hγd)
  refine tendsto_atTop_mono (fun n => ?_) (hg.comp hR)
  have hc : Continuous fun ω : E => ((1 + ‖ω‖) ^ (-γ)) ^ 2 :=
    ((continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by linarith [norm_nonneg ω] : (0 : ℝ) < 1 + ‖ω‖).ne').pow 2
  have e : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * γ)) = ((1 + ‖ω‖) ^ (-γ)) ^ 2 := fun ω => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  simp only [Function.comp_apply, e]
  exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun ω => sq_nonneg _) (Eventually.of_forall ball_subset_closedBall)

end MLEJets.Verify56b
