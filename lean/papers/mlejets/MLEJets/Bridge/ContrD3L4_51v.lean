import MLEJets.Bridge.ContrTailL4_51v
import MLEJets.Bridge.L2D3L4
import MLEJets.Bridge.L2NuisBaseL4

/-!
# (d3) of the contrast data with unbounded envelopes (`L⁴` route)

* `L2Rep.regL4_contr`, `L2Rep.hF2_contr_int`, `L2Rep.localM_contr_L4`: `RegL4`, (F2) at `η₀` and `LocalM` for the
  compressed representation `R.contr Q` without bounded envelopes (the integrability of `dᵣφₐφ_b`, derived from (E) and
  `EnvInt` by `intSymb_dr_of_localM`, replaces the bound used in `hF2_contr`).
* `L2Rep.unifQuadApproxOn_contr_base_L4`: (d3) at `η₀` of the contrast experiment `Cᴬ = AᵀΣA`
  (`unifQuadApproxOn_base_L4` on `R.contr Q`, `Q = (AᵀΣ₀A)^{-1/2}AᵀV`).
* `ContrNuisRem` (named statement: the nuisance remainder of (d3) for a covariance experiment, uniformly on
  balls × `H₁`; trivially true for `H₁ = {η₀}`, `contrNuisRem_singleton`), `unifQuadApproxOn_of_base_rem`
  ((d3) on `H₁` from (d3) at `η₀` and the remainder; the argument of `lkD3_of_base_rem` without the skeleton).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis MLEJets.DeriveSup MLEJets.DeriveRes MLEJets.MeanE
open AsymptoticStats (UnifQuadApproxOn quadCrit)
open scoped ENNReal Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace L2Rep

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*}
  [MeasurableSpace X]

/-- `RegL4` for the compression (`Π_{Qφ} ≤ Π_φ`). -/
theorem regL4_contr (R : L2Rep q N m X) {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ}
    {hQ : ∀ n, Q n * (Q n)ᵀ = 1} (hR : R.RegL4) (h0 : ∀ n a x, 0 ≤ R.M n a x) : (R.contr Q hQ).RegL4 := by
  refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
  filter_upwards [hR.2.2.2] with n hn a
  refine ⟨(R.integrable_contr_chrW (Q := Q) (hQ := hQ) (fun x => sq_nonneg _) ((hR.2.2.1 n a).pow 2)
    (hn a).1).1, (R.integrable_contr_chrW (Q := Q) (hQ := hQ)
      (fun x => by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _) ((hR.2.2.1 n a).pow 4)
      (hn a).2).1⟩

/-- **(F2) at `η₀` for the compression, unbounded envelopes**: `‖Q Dₐ Qᵀ‖ ≤ ‖Dₐ‖` once `dᵣφₐφ_b` is integrable. -/
theorem hF2_contr_int (R : L2Rep q N m X) {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ}
    {hQ : ∀ n, Q n * (Q n)ᵀ = 1} (h2 : R.HF2 {R.η₀})
    (hintd : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ a, R.IntSymb n (R.dr n a u R.η₀)) :
    (R.contr Q hQ).HF2 {(R.contr Q hQ).η₀} := by
  intro T ε hε
  filter_upwards [h2 T ε hε, hintd T] with n h2n hin u hu η hη a
  rw [mem_singleton_iff.1 hη]
  show ‖l2Mat ((R.contr Q hQ).ν n) ((R.contr Q hQ).φ n) (R.dr n a u R.η₀)‖ ≤ ε
  rw [R.contr_l2Mat (hin u hu a)]
  exact (norm_coiso_conj_le (hQ n) _).trans (h2n u hu R.η₀ rfl a)

/-- **`dᵣφₐφ_b` integrable on balls at `η₀`** from (E) (`|dᵣ| ≤ Mₐ`) and `EnvInt` (`(∑Mₐ)Π ∈ L¹`). -/
theorem intSymb_dr_of_localM (R : L2Rep q N m X) (hL : R.LocalM) (hR : R.RegL4)
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)) :
    ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ∀ a, R.IntSymb n (R.dr n a u R.η₀) := by
  intro T
  filter_upwards [hL.2.2 T, envInt_of_regL4 hR] with n hEn hIn u hu a i j
  have hM0 : ∀ b x, 0 ≤ R.M n b x := hL.2.1.1 n
  have hS := R.int_sumM n hIn
  refine hS.mono' ((hdm n a u).mul (((R.ortho n).memLp i).aestronglyMeasurable.mul
    ((R.ortho n).memLp j).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  have hEx := (hEn u (mem_closedBall_zero_iff.2 hu) R.η₀ rfl x).2.2.1 a
  have hle : |R.dr n a u R.η₀ x| ≤ |∑ b, R.M n b x| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => hM0 b x)]
    exact hEx.trans (Finset.single_le_sum (f := fun b => R.M n b x) (fun b _ => hM0 b x) (Finset.mem_univ a))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hle (abs_mul_le_chrW _ i j x) (abs_nonneg _) (abs_nonneg _)

/-- `LocalM` for the compression, unbounded envelopes. -/
theorem localM_contr_L4 (R : L2Rep q N m X) {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ}
    {hQ : ∀ n, Q n * (Q n)ᵀ = 1} (hL : R.LocalM) (hR : R.RegL4)
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)) : (R.contr Q hQ).LocalM := by
  have hI : ∀ᶠ n in atTop, R.EnvInt n := envInt_of_regL4 hR
  refine ⟨R.hF2_contr_int hL.1 (R.intSymb_dr_of_localM hL hR hdm), R.hF4_contr_L4 (Q := Q) (hQ := hQ) hL.2.1 hI, fun T => ?_⟩
  have h := hL.2.2 T
  exact h

/-- **(d3) at `η₀` of the contrast data, unbounded envelopes**: `unifQuadApproxOn_base_L4` on the compressed
representation. -/
theorem unifQuadApproxOn_contr_base_L4 {C : CovData m q N}
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hd : C.IsDeriv)
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η))
    (hdm : ∀ n a u, AEStronglyMeasurable (R.dr n a u R.η₀) (R.ν n)) (hL : R.LocalM) (hR : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T)) :
    UnifQuadApproxOn (Pb (contrCov C A hA).toExper (contrCov C A hA).toExper.η₀)
      (fun n u η y => (contrCov C A hA).toExper.L n u η y - (contrCov C A hA).toExper.L n 0 η y)
      (fun n => (contrCov C A hA).toExper.Z n (contrCov C A hA).toExper.η₀)
      (fun n => (contrCov C A hA).toExper.Γ n (contrCov C A hA).toExper.η₀) {C.η₀} := by
  have hQ : ∀ n, contrQ C A hA V n * (contrQ C A hA V n)ᵀ = 1 := contrQ_mul_transpose_l2 C A hA hW hη
  have hWA := R.whitens_contr C A hA hW hη hint
  have hdA : (contrCov C A hA).IsDeriv := contrCov_isDeriv C A hA hd
  have hLA : (R.contr (contrQ C A hA V) hQ).LocalM := R.localM_contr_L4 hL hR hdm
  have hRA : (R.contr (contrQ C A hA V) hQ).RegL4 := R.regL4_contr hR hL.2.1.1
  have hWA' := whitensAt_of_whitensCov hWA
  have hηA := L2Rep.nuisCondEigen_base_L4 hdA hWA' hη hLA hRA
  have hC2A : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn
      (fun u => (R.contr (contrQ C A hA V) hQ).D2r n a u (R.contr (contrQ C A hA V) hQ).η₀ x)
      (Metric.closedBall 0 T) := hC2
  have hc1 : ∀ i j, Tendsto (fun n => (contrCov C A hA).info n (R.contr (contrQ C A hA V) hQ).η₀ i j -
      (contrCov C A hA).info n (contrCov C A hA).η₀ i j) atTop (𝓝 0) := fun i j => by
    have e : (R.contr (contrQ C A hA V) hQ).η₀ = (contrCov C A hA).η₀ := hη
    simp only [e, sub_self, tendsto_const_nhds]
  exact unifQuadApproxOn_base_L4 (R := R.contr (contrQ C A hA V) hQ) (C := contrCov C A hA)
    (contrCov C A hA).isCovExper_toExper hdA hWA' hη hLA hRA hC2A hηA hc1

end L2Rep

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}

/-- **The nuisance remainder of (d3)** for an experiment, uniformly on `{‖u‖ ≤ T} × H₁` (named statement; the
content of `thm:lk-main`(c1)–(c2) uniformly in `η`, as `LkNuisRem` without the skeleton). -/
def ContrNuisRem (E : Exper Ω q N) (H₁ : Set N) : Prop :=
  ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}) atTop (𝓝 0)

/-- The remainder vanishes on `{η₀}`. -/
theorem contrNuisRem_singleton (E : Exper Ω q N) : ContrNuisRem E {E.η₀} := by
  intro T ε hε
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  symm
  refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := Pb E E.η₀ n))
  obtain ⟨u, -, η, hη, hεu⟩ := hω
  rw [mem_singleton_iff] at hη
  subst hη
  simp at hεu
  linarith

/-- **(d3) on `H₁` from (d3) at `η₀` and the nuisance remainder** (as `lkD3_of_base_rem`). -/
theorem unifQuadApproxOn_of_base_rem [NormedAddCommGroup N] {E : Exper Ω q N} {H₁ : Set N}
    (hbase : UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) {E.η₀})
    (hrem : ContrNuisRem E H₁) :
    UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) H₁ := by
  intro T ε hε
  have h1 := hbase T (ε / 2) (half_pos hε)
  have h2 := hrem T (ε / 2) (half_pos hε)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨u, hu, η, hη, hεu⟩
  by_cases hR : ε / 2 ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|
  · exact Or.inr ⟨u, hu, η, hη, hR⟩
  · refine Or.inl ⟨u, hu, E.η₀, mem_singleton _, ?_⟩
    rw [not_le] at hR
    have htri := abs_sub_abs_le_abs_sub
      (E.L n u η ω - E.L n 0 η ω - quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u)
      (E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω))
    have e : E.L n u η ω - E.L n 0 η ω - quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u -
        (E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)) =
        E.L n u E.η₀ ω - E.L n 0 E.η₀ ω - quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u := by ring
    rw [e] at htri
    show ε / 2 ≤ |E.L n u E.η₀ ω - E.L n 0 E.η₀ ω - quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u|
    linarith

end MLEJets.Bridge
