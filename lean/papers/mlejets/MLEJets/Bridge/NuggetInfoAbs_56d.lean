import MLEJets.Bridge.NuggetFold_56d

/-!
# `lem:pc-info` for a periodic density and symbols, information written as a trace

`info_sym_56d`: `P3_thm_info_folded_env` applied to the synthetic model `F_h exp(∑_a Δ_au_as_a)`, whose covariance matrix and
derivatives at `u = 0` are `Σ[F_h]` and `Σ[s_aF_h]`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `½tr(Σ[F]⁻¹Σ[s_aF]Σ[F]⁻¹Σ[s_bF])` on `C_h`. -/
def trI_56d {N : ℕ} (x : Fin N → E) (h : ℝ) (F : E → ℝ) (S : Fin q → (Fin d → ℝ) → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ((specCov volume x ((Ch h : Set E).indicator F))⁻¹ *
    specCov volume x ((Ch h : Set E).indicator fun ω => S a (WithLp.ofLp ω) * F ω) *
    (specCov volume x ((Ch h : Set E).indicator F))⁻¹ *
    specCov volume x ((Ch h : Set E).indicator fun ω => S b (WithLp.ofLp ω) * F ω)).trace / 2

/-- The exponent `∑_a Δ_au_as_a`. -/
def expo_56d (Δ : Fin q → ℝ) (S : Fin q → (Fin d → ℝ) → ℝ) (u : P3Vec q) (ω : E) : ℝ :=
  ∑ a, Δ a * u a * S a (WithLp.ofLp ω)

lemma expo_single_56d (Δ : Fin q → ℝ) (S : Fin q → (Fin d → ℝ) → ℝ) (a : Fin q) (t : ℝ) (ω : E) :
    expo_56d Δ S (t • EuclideanSpace.single a 1) ω = Δ a * t * S a (WithLp.ofLp ω) := by
  unfold expo_56d
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The synthetic model** `F_h exp(∑_a Δ_au_as_a)` for bounded measurable symbols. -/
def synth_56d {N : ℕ → ℕ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hm : ∀ n, Function.Injective (m n)) (Fh : ℝ → E → ℝ) (hpos : ∀ n ω, 0 < Fh (h n) ω)
    (hFint : ∀ n, IntegrableOn (Fh (h n)) (Ch (h n))) (S : ℕ → Fin q → (Fin d → ℝ) → ℝ) (hsm : ∀ n a, Measurable (S n a))
    (B : ℕ → ℝ) (hB : ∀ n a ω, |S n a ω| ≤ B n) (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ n a, 0 < Δ n a) : P3FoldCov q 0 d :=
  have hSm : ∀ n a, Measurable fun ω : E => S n a (WithLp.ofLp ω) := fun n a =>
    (hsm n a).comp (PiLp.continuous_ofLp 2 _).measurable
  have hint : ∀ n (u : P3Vec q) (_ : P3Vec 0),
      IntegrableOn (fun ω => Fh (h n) ω * Real.exp (expo_56d (Δ n) (S n) u ω)) (Ch (h n)) := fun n u _ => by
    have hbd : ∀ ω : E, |expo_56d (Δ n) (S n) u ω| ≤ ∑ a, |Δ n a * u a| * B n := fun ω =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB n a _) (abs_nonneg _))
    refine Integrable.mul_bdd (c := Real.exp (∑ a, |Δ n a * u a| * B n)) (hFint n) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun a _ => (hSm n a).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hbd ω))
  { N := N
    η0 := 0
    Δ := Δ
    noise := none
    h := h
    x := fun n j => h n • zE (m n j)
    F := fun n u _ ω => Fh (h n) ω * Real.exp (expo_56d (Δ n) (S n) u ω)
    dF := fun n _ a ω => S n a (WithLp.ofLp ω) * Fh (h n) ω
    Δ_pos := hΔ
    F_int := hint
    dF_meas := fun n _ a => (hSm n a).aestronglyMeasurable.mul (hFint n).aestronglyMeasurable
    lip := fun n _ a => by
      have hB0 : 0 ≤ B n := (abs_nonneg _).trans (hB n a 0)
      set b := Δ n a * B n
      have hb : 0 ≤ b := mul_nonneg (hΔ n a).le hB0
      refine ⟨1, one_pos, fun ω => Fh (h n) ω * (Real.exp b * b), (hFint n).mul_const _, fun ω _ t ht => ?_⟩
      have ht1 : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
      have e0 : expo_56d (Δ n) (S n) (0 : P3Vec q) ω = 0 := by simp [expo_56d]
      rw [expo_single_56d, e0, Real.exp_zero, mul_one, ← mul_sub_one, abs_mul, abs_of_pos (hpos n ω)]
      show _ ≤ Fh (h n) ω * (Real.exp b * b) * |t|
      rw [mul_assoc (Fh (h n) ω)]
      refine mul_le_mul_of_nonneg_left ?_ (hpos n ω).le
      have hy : |Δ n a * t * S n a (WithLp.ofLp ω)| ≤ b * |t| := by
        rw [abs_mul, abs_mul, abs_of_pos (hΔ n a)]
        calc Δ n a * |t| * |S n a (WithLp.ofLp ω)| ≤ Δ n a * |t| * B n :=
              mul_le_mul_of_nonneg_left (hB n a _) (mul_nonneg (hΔ n a).le (abs_nonneg _))
          _ = _ := by simp only [b]; ring
      have hy1 : b * |t| ≤ b := mul_le_of_le_one_right hb ht1
      calc |Real.exp (Δ n a * t * S n a (WithLp.ofLp ω)) - 1| ≤ _ := abs_exp_sub_one_le' _
        _ ≤ Real.exp b * (b * |t|) := mul_le_mul (Real.exp_le_exp.2 (hy.trans hy1)) hy (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    deriv := fun n _ a ω _ => by
      simp only [expo_single_56d]
      have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (Δ n a)).mul_const (S n a (WithLp.ofLp ω))).exp.const_mul (Fh (h n) ω)
      simp only [id, mul_zero, zero_mul, Real.exp_zero, one_mul, mul_one] at h1
      convert h1 using 1; ring
    pd := P3FoldCov.pd_of_grid m (fun _ _ => rfl) hm hh (fun n u _ ω => mul_pos (hpos n ω) (Real.exp_pos _)) hint }

set_option maxHeartbeats 1000000 in
/-- **`lem:pc-info`** (`supp/part3.tex`): `Δ(I − Ĩ)Δ → 0`, `I_{ab} = ½tr(S_aΠS_bΠ)` written as `trI_56d`,
`Ĩ_{ab} = |D|/(2(2π)^d)∫_{C_h}s_as_b`, for a periodic density `F_h`, symbols bounded by an envelope system. -/
theorem info_sym_56d {N : ℕ → ℕ} {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hm : ∀ n, Function.Injective (m n))
    (Fh : ℝ → E → ℝ) {CF Mx Cg : ℝ} (hF : P3PcFactsHyp Fh CF Mx Cg) {β Cf c0 CI : ℝ} (hFG : GridHyp Fh β Cf c0 CI)
    (hFe : ∀ h ω, Fh h (-ω) = Fh h ω) (hper : ∀ n q ω, Fh (h n) (ω + dualPt (h n) q) = Fh (h n) ω)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hFint : ∀ n, IntegrableOn (Fh (h n)) (Ch (h n)))
    {S Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} (hsm : ∀ n a, Measurable (S n a)) (hse : ∀ n a ω, S n a (-ω) = S n a ω)
    (hMe0 : ∀ n a ω, 0 ≤ Me n a ω) (hMec : ∀ n a, Continuous (Me n a)) (hMb : ∀ n a ω, Me n a ω ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hsb : ∀ n a ω, |S n a ω| ≤ K * Me n a ω)
    (hsd : ∀ n a, ∀ y ∈ {ω : E | ω ∈ Ch (h n) ∧ 1 ≤ ‖ω‖}, ∃ D : E →L[ℝ] ℝ,
      HasFDerivAt (fun ω : E => S n a (WithLp.ofLp ω)) D y ∧
        ‖D‖ ≤ K * Me n a (WithLp.ofLp y) * mEnv (h n) 1 (WithLp.ofLp y))
    (Δ : ℕ → Fin q → ℝ) {A : ℝ} (hA0 : 0 ≤ A) (henv : ∀ a, GridEnvSys (d := d) h (fun n => Me n a) (fun n => Δ n a) A)
    (hΔ : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω ∧
      Δ n a = ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω) ^ (-(1 : ℝ) / 2)) :
    Tendsto (fun n => P3norm (Δ n) (trI_56d (fun j => h n • zE (m n j)) (h n) (Fh (h n)) (S n) -
      p3JmatS h S ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 0) := by
  have hΔpos : ∀ n a, 0 < Δ n a := fun n a => by rw [(hΔ n a).2]; exact Real.rpow_pos_of_pos (hΔ n a).1 _
  set Cv := synth_56d hh m hm Fh (fun n ω => hF.pos _ (hh n) ω) hFint S hsm (fun _ => K)
    (fun n a ω => (hsb n a ω).trans (mul_le_of_le_one_right hK (hMb n a ω))) Δ hΔpos with hCv
  choose! s' hs1 hs2 using hsd
  have hx : ∀ n, Function.Injective (Cv.x n) := fun n i j hij => hm n (smul_zE_injective (hh n).ne' hij)
  have hF0 : ∀ n, Cv.F n 0 Cv.η0 = Fh (Cv.h n) := fun n => funext fun ω => by
    show Fh (h n) ω * Real.exp (expo_56d (Δ n) (S n) 0 ω) = Fh (h n) ω
    simp [expo_56d]
  let Aₜ : P3Atoms q 0 Cv.toCovData.N :=
    { Lreml := fun _ _ _ _ => 0, specLo := fun _ _ _ => 0, specHi := fun _ _ _ => 0, sigR := fun _ _ _ => 0,
      sigD := fun _ _ _ _ => 0, bessel := fun _ => True, envL2 := fun _ _ => 0, envL4 := fun _ _ => 0,
      envSup := fun _ _ _ => 0, lowFreq := fun _ _ => True, envE := fun _ _ _ => True, nuis1 := fun _ _ _ => True,
      nuis2 := fun _ _ _ => True, baseB := fun _ => True }
  have key := P3_thm_info_folded_env Cv Aₜ (S := S) Fh hF hFG hFe hper hh hh1 htend hF0 (fun n a ω _ => rfl) hx hDm hDd hDd0 hDf
    (fun n j => ⟨(hgrid n _).2 ⟨j, rfl⟩, m n j, by rw [latticePt_eq_smul_zE]; rfl⟩)
    (fun n k hk => by
      rw [latticePt_eq_smul_zE] at hk
      obtain ⟨j, hj⟩ := (hgrid n k).1 hk
      exact ⟨j, by rw [latticePt_eq_smul_zE, ← hj]; rfl⟩)
    hFint hsm hse (Me := Me) hMe0 hMec (fun n => ⟨1, hMb n⟩) hK hsb s'
    (fun n a y hy => (hs1 n a y hy).hasFDerivWithinAt) hs2 hA0 henv hΔ
  refine key.congr fun n => ?_
  congr 2
  rw [(Cv.toCovData.isCovAt_toModel Aₜ).Info_eq n]
  have e : Cv.toCovData.Sig n 0 Cv.toCovData.η0 = specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (Fh (h n))) :=
    Cv.toCovData_hSig hF0 n
  ext a b
  simp only [trI_56d, of_apply]
  rw [e]; rfl

end MLEJets.Bridge
end
