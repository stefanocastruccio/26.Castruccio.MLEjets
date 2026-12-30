import MLEJets.Bridge.ThmLkMainPaper_57e
import AsymptoticStats.ContiguityEigen

/-!
# The hypotheses of `thm:lk-main` are satisfiable

Model: independent `yᵢ ~ N(0, exp(u/√(n+1) + η w(i)))`, `i = 0,…,n`, `w(i) = e^{-i}` (one parameter `u`, nuisance
`η ∈ H = [-1,1]`, truth `(0,0)`), `Uₙ = {|u| ≤ √(n+1)/2}`, `𝒰ₙ = {|u| ≤ √(n+1)}`. `Γₙ = 1/2`.

* `lkFull_witness_57e`: all the hypotheses `LkFull_57e` hold, with `H₁ = H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.Wit57e

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set Real
open GaussianLean.L2Compression MLEJets.HSAnalysis
open scoped ENNReal

/-- `tₙ = 1/√(n+1)`. -/
def tn (n : ℕ) : ℝ := (√(n + 1))⁻¹
/-- `w(x) = e^{-max(x,0)}`. -/
def ww (x : ℝ) : ℝ := exp (-(max x 0))

lemma tn_pos (n : ℕ) : 0 < tn n := by unfold tn; positivity
lemma tn_sq (n : ℕ) : tn n ^ 2 = ((n : ℝ) + 1)⁻¹ := by
  unfold tn; rw [inv_pow, Real.sq_sqrt (by positivity)]
lemma tn_le (n : ℕ) : tn n ≤ 1 := by
  unfold tn; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
lemma tn_tendsto : Tendsto tn atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
lemma ww_pos (x : ℝ) : 0 < ww x := exp_pos _
lemma ww_le (x : ℝ) : ww x ≤ 1 := by
  unfold ww; rw [exp_le_one_iff]; linarith [le_max_right x 0]

/-- `νₙ = ∑_{i ≤ n} δᵢ`. -/
def nu (n : ℕ) : Measure ℕ := ∑ i ∈ Finset.range (n + 1), Measure.dirac i

lemma nu_int (n : ℕ) (f : ℕ → ℝ) : Integrable f (nu n) ∧ ∫ x, f x ∂nu n = ∑ i ∈ Finset.range (n + 1), f i := by
  have h : ∀ i ∈ Finset.range (n + 1), Integrable f (Measure.dirac i) := fun i _ => integrable_dirac (by finiteness)
  refine ⟨integrable_finsetSum_measure.2 h, ?_⟩
  rw [nu, integral_finsetSum_measure h]
  exact Finset.sum_congr rfl fun i _ => integral_dirac _ _

lemma aesm {F : Type*} [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [OpensMeasurableSpace F] (μ : Measure ℕ) (f : ℕ → F) : AEStronglyMeasurable f μ :=
  (measurable_of_countable f).aestronglyMeasurable

/-- `φᵢ = 1_{i}`. -/
def ph (n : ℕ) (i : Fin (n + 1)) (x : ℕ) : ℝ := if x = i then 1 else 0

lemma ph_mul (n : ℕ) (i l : Fin (n + 1)) (x : ℕ) : ph n i x * ph n l x = if x = i then (if i = l then 1 else 0) else 0 := by
  unfold ph
  by_cases h : x = i
  · subst h
    by_cases h2 : i = l
    · simp [h2]
    · have : (i : ℕ) ≠ l := fun e => h2 (Fin.ext e)
      simp [this, h2]
  · simp [h]

lemma int_ph (n : ℕ) (g : ℕ → ℝ) (i l : Fin (n + 1)) :
    ∫ x, g x * (ph n i x * ph n l x) ∂nu n = if i = l then g i else 0 := by
  rw [(nu_int n _).2, Finset.sum_eq_single (i : ℕ)]
  · simp only [ph_mul]; by_cases h : i = l <;> simp [h]
  · intro b _ hb; simp [ph_mul, hb]
  · intro h; exact absurd (Finset.mem_range.2 i.2) h

lemma chr (n : ℕ) (x : ℕ) : chrW (ph n) x = if x < n + 1 then 1 else 0 := by
  unfold chrW ph
  by_cases h : x < n + 1
  · rw [Finset.sum_eq_single (⟨x, h⟩ : Fin (n + 1))]
    · simp [h]
    · intro b _ hb
      have : x ≠ b := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x ≠ i := fun e => h (e ▸ i.2)
    simp [this]

lemma chr_le (n : ℕ) (x : ℕ) : 0 ≤ chrW (ph n) x ∧ chrW (ph n) x ≤ 1 := by rw [chr]; split_ifs <;> norm_num

lemma ortho (n : ℕ) : L2Ortho (nu n) (ph n) := by
  refine ⟨fun i => ?_, fun i l => ?_⟩
  · exact (memLp_two_iff_integrable_sq (aesm _ _)).2 (nu_int n _).1
  · have := int_ph n (fun _ => 1) i l
    simpa using this

lemma l2Mat_eq (n : ℕ) (g : ℕ → ℝ) : l2Mat (nu n) (ph n) g = Matrix.diagonal fun i : Fin (n + 1) => g i := by
  ext i l
  simp only [l2Mat, of_apply, int_ph, diagonal_apply]

/-- The derivative functional `h ↦ h₀`. -/
abbrev p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

lemma norm_p0 : ‖p0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_le_pi_norm v 0

/-- The exponent and the family of symbols `exp(utₙ + κηw(x)) - 1`; `κ = 1`: the model; `κ = 0`: base points `η`. -/
def ex (κ : ℝ) (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (x : ℕ) : ℝ := u 0 * tn n + κ * η * ww x

/-- The representation. -/
def rep (κ e : ℝ) (h : κ * e = 0) : L2Rep 1 ℝ (fun n => n + 1) ℕ where
  ν := nu
  φ := ph
  ortho := ortho
  η₀ := e
  r n u η x := exp (ex κ n u η x) - 1
  r_zero n x := by simp [ex, h]
  Dr n u η x := (exp (ex κ n u η x) * tn n) • p0
  D2r n _ u η x := (exp (ex κ n u η x) * tn n * tn n) • p0
  M n _ _ := exp 2 * tn n
  ρ _ x := x

/-- `Σₙ(u,η) = diag exp(utₙ + ηw(i))`. -/
def cov : CovData (fun n => n + 1) 1 ℝ where
  Sig n u η := Matrix.diagonal fun i : Fin (n + 1) => exp (ex 1 n u η i)
  dSig n η _ := Matrix.diagonal fun i : Fin (n + 1) => exp (ex 1 n 0 η i) * tn n
  η₀ := 0
  Sig_pd n u η := PosDef.diagonal fun i => exp_pos _
  dSig_symm n η a := diagonal_transpose _

/-- `V' = diag exp(ηw(i)/2)`. -/
def VV (e : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal fun i => exp (e * ww i / 2)

lemma VV_inv (e : ℝ) (n : ℕ) : IsUnit (VV e n).det ∧ (VV e n)⁻¹ = Matrix.diagonal fun i : Fin (n + 1) => exp (-(e * ww i / 2)) := by
  have h : VV e n * (Matrix.diagonal fun i : Fin (n + 1) => exp (-(e * ww i / 2))) = 1 := by
    rw [VV, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    rw [← exp_add, add_neg_cancel, exp_zero]
  exact ⟨isUnit_det_of_right_inverse h, inv_eq_right_inv h⟩

lemma white (κ e : ℝ) (h : κ * e = 0) (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (hη : ∀ x : ℕ, η * ww x - e * ww x = κ * η * ww x) :
    (VV e n)⁻¹ * cov.Sig n u η * ((VV e n)⁻¹)ᵀ = 1 + (rep κ e h).Eη n u η := by
  have e1 : (rep κ e h).Eη n u η = Matrix.diagonal fun i : Fin (n + 1) => exp (ex κ n u η i) - 1 := l2Mat_eq n _
  rw [e1, (VV_inv e n).2, diagonal_transpose, cov, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one,
    diagonal_add]
  congr 1; funext i
  rw [← exp_add, ← exp_add, add_sub_cancel]
  congr 1
  have := hη i
  simp only [ex]; linarith

lemma hasDr (κ : ℝ) (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (x : ℕ) :
    HasFDerivAt (fun v : Fin 1 → ℝ => exp (ex κ n v η x)) ((exp (ex κ n u η x) * tn n) • p0) u := by
  have h1 : HasFDerivAt (fun v : Fin 1 → ℝ => ex κ n v η x) (tn n • p0) u := by
    have := ((p0.hasFDerivAt (x := u)).mul_const (tn n)).add_const (κ * η * ww x)
    exact this
  exact h1.exp.congr_fderiv (by rw [smul_smul])

/-- Exponents are at most `2` where `|u|tₙ ≤ 1`, `|η| ≤ 1`, `|κ| ≤ 1`. -/
lemma ex_le {κ : ℝ} (hκ : |κ| ≤ 1) {n : ℕ} {u : Fin 1 → ℝ} (hu : |u 0| * tn n ≤ 1) {η : ℝ} (hη : |κ * η| ≤ 1) (x : ℕ) :
    |ex κ n u η x| ≤ 2 := by
  unfold ex
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (κ * η), abs_of_pos (tn_pos n), abs_of_pos (ww_pos _)]
  have := mul_le_one₀ hη (ww_pos (x : ℝ)).le (ww_le x)
  linarith

/-- `𝒰ₙ`. -/
def UU (c : ℝ) (n : ℕ) : Set (Fin 1 → ℝ) := {u | |u 0| * tn n ≤ c}

lemma UU_ball {c : ℝ} (hc : 0 < c) (T : ℝ) : ∀ᶠ n in atTop, Metric.closedBall (0 : Fin 1 → ℝ) T ⊆ UU c n := by
  have h := (tn_tendsto.const_mul |T|)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with n hn u hu
  have h1 : |u 0| ≤ |T| := ((norm_le_pi_norm u 0).trans (mem_closedBall_zero_iff.1 hu)).trans (le_abs_self T)
  exact (mul_le_mul_of_nonneg_right h1 (tn_pos n).le).trans hn.le

/-- (E) wherever `|u|tₙ ≤ 1`, `|κη| ≤ 1`. -/
lemma ept {κ e : ℝ} (h : κ * e = 0) (hκ : |κ| ≤ 1) {n : ℕ} {u : Fin 1 → ℝ} (hu : u ∈ UU 1 n) {η : ℝ} (hη : |κ * η| ≤ 1) :
    (rep κ e h).Ept n u η := by
  intro x
  have h2 : exp (ex κ n u η x) ≤ exp 2 := exp_le_exp.2 ((le_abs_self _).trans (ex_le hκ hu hη x))
  have he := exp_pos (ex κ n u η x)
  have ht := tn_pos n
  have hs : ∀ (c : ℝ) (a : Fin 1), (c • p0) (Pi.single a 1) = c := fun c a => by
    rw [Subsingleton.elim a 0]; simp
  refine ⟨(hasDr κ n u η x).sub_const 1, fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · have e1 : (fun v => (rep κ e h).Dr n v η x (Pi.single a 1)) = fun v => exp (ex κ n v η x) * tn n :=
      funext fun v => hs _ a
    rw [e1]
    exact ((hasDr κ n u η x).mul_const (tn n)).congr_fderiv (by
      show _ = (exp (ex κ n u η x) * tn n * tn n) • p0
      rw [smul_smul]; congr 1; ring)
  · show |((exp (ex κ n u η x) * tn n) • p0) (Pi.single a 1)| ≤ exp 2 * tn n
    rw [hs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right h2 ht.le
  · show |((exp (ex κ n u η x) * tn n * tn n) • p0) (Pi.single b 1)| ≤ exp 2 * tn n * (exp 2 * tn n)
    rw [hs, abs_of_pos (by positivity)]
    have h3 : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num)
    calc _ ≤ exp 2 * tn n * tn n := by gcongr
      _ ≤ exp 2 * tn n * (exp 2 * tn n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_mul_of_one_le_left ht.le h3

lemma sum_pi (n k : ℕ) (c : ℝ) : ∑ i ∈ Finset.range (n + 1), c ^ k * chrW (ph n) i = c ^ k * (n + 1) := by
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun i hi => by rw [chr, ite_eq_left (Finset.mem_range.1 hi)]]
  simp

lemma hf4 (κ e : ℝ) (h : κ * e = 0) : (rep κ e h).HF4 := by
  have ht : ∀ n : ℕ, ((n : ℝ) + 1) * tn n ^ 2 = 1 := fun n => by
    rw [tn_sq]; exact mul_inv_cancel₀ (by positivity)
  refine ⟨fun n _ _ => mul_nonneg (exp_pos _).le (tn_pos n).le, ⟨exp 2 ^ 2, Eventually.of_forall fun n a => ?_⟩, fun a => ?_,
    fun a A ε hε => ?_⟩
  · show ∫ x, (exp 2 * tn n) ^ 2 * chrW (ph n) x ∂nu n ≤ _
    rw [(nu_int n _).2, sum_pi]
    refine le_of_eq ?_
    calc _ = exp 2 ^ 2 * (((n : ℝ) + 1) * tn n ^ 2) := by ring
      _ = _ := by rw [ht, mul_one]
  · have e1 : (fun n : ℕ => ∫ x, (exp 2 * tn n) ^ 4 * chrW (ph n) x ∂nu n) = fun n => exp 2 ^ 4 * tn n ^ 2 := by
      funext n
      rw [(nu_int n _).2, sum_pi]
      calc _ = exp 2 ^ 4 * tn n ^ 2 * (((n : ℝ) + 1) * tn n ^ 2) := by ring
        _ = _ := by rw [ht, mul_one]
    show Tendsto (fun n : ℕ => ∫ x, (exp 2 * tn n) ^ 4 * chrW (ph n) x ∂nu n) atTop (𝓝 0)
    rw [e1]
    simpa using (tn_tendsto.pow 2).const_mul (exp 2 ^ 4)
  · have h1 := tn_tendsto.const_mul (exp 2)
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds hε)).mono fun n hn _ _ => hn.le

lemma hf2 (κ e : ℝ) (h : κ * e = 0) (hκ : |κ| ≤ 1) {Hs : Set ℝ} (hH : ∀ η ∈ Hs, |κ * η| ≤ 1) : (rep κ e h).HF2 Hs := by
  intro T ε hε
  have h1 := tn_tendsto.const_mul (exp 2)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε), UU_ball one_pos T] with n hn hb u hu η hη a
  refine (norm_l2Mat_le ((rep κ e h).ortho n) (B := exp 2 * tn n) ⟨aesm _ _, ae_of_all _ fun x => ?_⟩
    (mul_nonneg (exp_pos _).le (tn_pos n).le)).trans hn.le
  exact ((ept h hκ (hb (mem_closedBall_zero_iff.2 hu)) (hH η hη)) x).2.2.1 a

lemma localM (κ e : ℝ) (h : κ * e = 0) (hκ : |κ| ≤ 1) : (rep κ e h).LocalM :=
  ⟨hf2 κ e h hκ fun η hη => by rw [mem_singleton_iff.1 hη]; show |κ * e| ≤ 1; rw [h]; simp, hf4 κ e h, fun T => by
    filter_upwards [UU_ball one_pos T] with n hb u hu η hη
    refine ept h hκ (hb hu) ?_
    rw [mem_singleton_iff.1 hη]; show |κ * e| ≤ 1; rw [h]; simp⟩

lemma regL4 (κ e : ℝ) (h : κ * e = 0) : (rep κ e h).RegL4 :=
  ⟨fun _ _ => aesm _ _, fun _ _ => aesm _ _, fun _ _ => aesm _ _,
    Eventually.of_forall fun n _ => ⟨(nu_int n _).1, (nu_int n _).1⟩⟩

lemma c2 (κ e : ℝ) (h : κ * e = 0) (T : ℝ) : ∀ᶠ n in atTop, ∀ (a : Fin 1) (x : ℕ),
    ContinuousOn (fun u => (rep κ e h).D2r n a u (rep κ e h).η₀ x) (Metric.closedBall 0 T) := by
  refine Eventually.of_forall fun n a x => Continuous.continuousOn ?_
  show Continuous fun u : Fin 1 → ℝ => (exp (ex κ n u e x) * tn n * tn n) • p0
  unfold ex; fun_prop

open scoped Matrix.Norms.L2Operator in
lemma isDeriv : cov.IsDeriv := by
  intro n η a
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha
  have h : ∀ i : Fin (n + 1), HasDerivAt (fun t : ℝ => exp (ex 1 n (t • Pi.single 0 1) η i)) (exp (ex 1 n 0 η i) * tn n) 0 :=
    fun i => by
      have h1 : HasDerivAt (fun t : ℝ => ex 1 n (t • Pi.single 0 1) η i) (tn n) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (tn n)).add_const (1 * η * ww i)
        simpa [ex] using this
      have h2 := h1.exp
      simpa using h2
  have h3 : HasDerivAt (fun t : ℝ => fun i : Fin (n + 1) => exp (ex 1 n (t • Pi.single 0 1) η i))
      (fun i => exp (ex 1 n 0 η i) * tn n) 0 := hasDerivAt_pi.2 h
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonalLinearMap (Fin (n + 1)) ℝ ℝ
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 rfl

lemma eig : EigBdd (fun n => cov.info n cov.η₀) := by
  have h : ∀ n, cov.info n cov.η₀ 0 0 = 1 / 2 := fun n => by
    have e0 : cov.Sig n 0 cov.η₀ = 1 := by
      show Matrix.diagonal _ = _
      rw [← diagonal_one]; congr 1; funext i; simp [ex, cov]
    have e1 : cov.dSig n cov.η₀ 0 = Matrix.diagonal fun _ => tn n := by
      show Matrix.diagonal _ = _
      congr 1; funext i; simp [ex, cov]
    simp only [CovData.info, of_apply, e0, e1, inv_one, Matrix.one_mul, Matrix.mul_one, diagonal_mul_diagonal,
      trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sq, tn_sq]; push_cast
    rw [mul_inv_cancel₀ (by positivity)]
  refine ⟨1 / 2, 1 / 2, by norm_num, Eventually.of_forall fun n x => ?_⟩
  have e : quad (cov.info n cov.η₀) x = 1 / 2 * (x ⬝ᵥ x) := by
    simp only [quad, dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h]; ring
  exact ⟨e.ge, e.le⟩

lemma hf5 (κ e : ℝ) (h : κ * e = 0) : (rep κ e h).HF5 2 1 := by
  refine ⟨by norm_num, Eventually.of_forall fun n A hA => ⟨fun g B hB hg => ?_, fun g _ => ?_⟩⟩
  · show ∫ x in {x : ℕ | (x : ℝ) ≤ A}, |g x| * chrW (ph n) x ∂nu n ≤ _
    rw [← integral_indicator (MeasurableSet.of_discrete), (nu_int n _).2]
    have hpt : ∀ i ∈ Finset.range (n + 1), {x : ℕ | (x : ℝ) ≤ A}.indicator (fun x => |g x| * chrW (ph n) x) i ≤
        if (i : ℝ) ≤ A then B else 0 := fun i _ => by
      by_cases hi : (i : ℝ) ≤ A
      · rw [indicator_of_mem (show i ∈ {x : ℕ | (x : ℝ) ≤ A} from hi), ite_eq_left hi]
        calc |g i| * chrW (ph n) i ≤ B * 1 := mul_le_mul (hg i hi) (chr_le n i).2 (chr_le n i).1 hB
          _ = B := mul_one B
      · rw [indicator_of_notMem (show i ∉ {x : ℕ | (x : ℝ) ≤ A} from hi), ite_eq_right hi]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (((Finset.range (n + 1)).filter fun i : ℕ => (i : ℝ) ≤ A).card : ℝ) ≤ A + 1 := by
      have h1 : ((Finset.range (n + 1)).filter fun i : ℕ => (i : ℝ) ≤ A) ⊆ Finset.range (⌊A⌋₊ + 1) := fun i hi => by
        rw [Finset.mem_range, Nat.lt_succ_iff]; exact Nat.le_floor (Finset.mem_filter.1 hi).2
      have h2 := Finset.card_le_card h1
      rw [Finset.card_range] at h2
      have h3 : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ A + 1 := by push_cast; linarith [Nat.floor_le (show 0 ≤ A by linarith)]
      exact (by exact_mod_cast h2 : ((_ : ℕ) : ℝ) ≤ ((⌊A⌋₊ + 1 : ℕ) : ℝ)).trans h3
    calc _ ≤ (A + 1) * B := mul_le_mul_of_nonneg_right hc hB
      _ ≤ 2 * A ^ 1 * B := mul_le_mul_of_nonneg_right (by linarith) hB
  · show ∫ x in {x : ℕ | A < (x : ℝ)}, g x ^ 2 * chrW (ph n) x ∂nu n ≤ 2 * ∫ x in {x : ℕ | A < (x : ℝ)}, g x ^ 2 ∂nu n
    have h1 : ∫ x in {x : ℕ | A < (x : ℝ)}, g x ^ 2 * chrW (ph n) x ∂nu n ≤ ∫ x in {x : ℕ | A < (x : ℝ)}, g x ^ 2 ∂nu n :=
      integral_mono (nu_int n _).1.restrict (nu_int n _).1.restrict fun x =>
        mul_le_of_le_one_right (sq_nonneg _) (chr_le n x).2
    have h2 : 0 ≤ ∫ x in {x : ℕ | A < (x : ℝ)}, g x ^ 2 ∂nu n := integral_nonneg fun x => sq_nonneg _
    linarith

lemma hw (κ e : ℝ) (h : κ * e = 0) : (rep κ e h).HW ww := by
  have hsm : Summable fun i : ℕ => exp (-1) ^ i := summable_geometric_of_lt_one (exp_pos _).le (by
    rw [exp_lt_one_iff]; norm_num)
  refine ⟨fun x => ⟨(ww_pos x).le, ww_le x⟩, ?_, fun A => exp (-A) * ∑' i : ℕ, exp (-1) ^ i, ?_,
    Eventually.of_forall fun n A hA => ⟨(nu_int n _).1.restrict, ?_⟩⟩
  · refine (tendsto_exp_neg_atTop_nhds_zero).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [ww, max_eq_left hx]
  · simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const (∑' i : ℕ, exp (-1) ^ i)
  · show ∫ x in {x : ℕ | A < (x : ℝ)}, ww x ^ 2 ∂nu n ≤ _
    rw [← integral_indicator (MeasurableSet.of_discrete), (nu_int n _).2]
    have hpt : ∀ i ∈ Finset.range (n + 1), {x : ℕ | A < (x : ℝ)}.indicator (fun x => ww x ^ 2) i ≤
        exp (-A) * exp (-1) ^ i := fun i _ => by
      by_cases hi : A < (i : ℝ)
      · rw [indicator_of_mem (show i ∈ {x : ℕ | A < (x : ℝ)} from hi), ww, max_eq_left (Nat.cast_nonneg i), ← exp_natCast_mul,
          ← exp_natCast_mul, ← exp_add]
        refine exp_le_exp.2 ?_
        push_cast; linarith
      · rw [indicator_of_notMem (show i ∉ {x : ℕ | A < (x : ℝ)} from hi)]; positivity
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsm.sum_le_tsum _ fun _ _ => by positivity) (exp_pos _).le

lemma base (η : ℝ) : LkBaseInt_57e ℕ cov η := by
  refine ⟨rep 0 η (zero_mul _), VV η, rfl, fun n => ⟨(VV_inv η n).1, ?_, fun u => ?_⟩, localM 0 η _ (by simp), regL4 0 η _,
    c2 0 η _, fun n u i l => (nu_int n _).1⟩
  · show VV η n * (VV η n)ᵀ = cov.Sig n 0 η
    rw [VV, diagonal_transpose, diagonal_mul_diagonal, cov]
    congr 1; funext i
    rw [← exp_add]; congr 1; simp [ex]
  · exact white 0 η (zero_mul _) n u η fun x => by ring

/-- The nuisance derivative `exp(utₙ + ηw)w·id`. -/
def Gn (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (x : ℕ) : ℝ →L[ℝ] ℝ := (exp (ex 1 n u η x) * ww x) • ContinuousLinearMap.id ℝ ℝ

lemma norm_Gn (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (x : ℕ) : ‖Gn n u η x‖ = exp (ex 1 n u η x) * ww x := by
  rw [Gn, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    abs_of_pos (mul_pos (exp_pos _) (ww_pos _))]

lemma hasEta (n : ℕ) (u : Fin 1 → ℝ) (η : ℝ) (x : ℕ) : HasFDerivAt (fun e : ℝ => exp (ex 1 n u e x)) (Gn n u η x) η := by
  have h1 : HasDerivAt (fun e : ℝ => ex 1 n u e x) (ww x) η := by
    have := (((hasDerivAt_id η).const_mul 1).mul_const (ww x)).const_add (u 0 * tn n)
    simpa [ex] using this
  refine h1.exp.hasFDerivAt.congr_fderiv ?_
  ext; simp [Gn]

/-- **The hypotheses `LkFull_57e` of `thm:lk-main` hold in the model.** -/
theorem lkFull_witness_57e :
    LkFull_57e cov (rep 1 0 (mul_zero 1)) (VV 0) (UU (1 / 2)) (UU 1) (Metric.closedBall (0 : ℝ) 1)
      (Metric.closedBall (0 : ℝ) 1) := by
  set R := rep 1 0 (mul_zero 1) with hR
  have hHe : ∀ η ∈ Metric.closedBall (0 : ℝ) 1, |1 * η| ≤ 1 := fun η hη => by
    rw [one_mul]; exact mem_closedBall_zero_iff.1 hη
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hW : R.WhitensCov cov.Sig (VV 0) := fun n => by
    refine ⟨(VV_inv 0 n).1, ?_, fun u η => white 1 0 (mul_zero 1) n u η fun x => by ring⟩
    show VV 0 n * (VV 0 n)ᵀ = cov.Sig n 0 0
    rw [VV, diagonal_transpose, diagonal_mul_diagonal, cov]
    congr 1; funext i; simp [ex]
  have hexp : ∀ n, ∀ u ∈ UU 1 n, ∀ η ∈ Metric.closedBall (0 : ℝ) 1, ∀ x : ℕ,
      exp (-2) ≤ exp (ex 1 n u η x) ∧ exp (ex 1 n u η x) ≤ exp 2 := fun n u hu η hη x => by
    have := abs_le.1 (ex_le h1 hu (hHe η hη) x)
    exact ⟨exp_le_exp.2 this.1, exp_le_exp.2 this.2⟩
  have hspecA : ∀ n, ∀ u ∈ UU 1 n, ∀ η ∈ Metric.closedBall (0 : ℝ) 1, ∀ i,
      exp (-2) ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ∧
        1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ≤ exp 2 :=
    fun n u hu η hη i => by
      refine AsymptoticStats.eigenvalues_one_add_mem_of_quad _ (fun y => ?_) i
      have e1 : l2Mat (R.ν n) (R.φ n) (R.r n u η) = Matrix.diagonal fun i : Fin (n + 1) => exp (ex 1 n u η i) - 1 := l2Mat_eq n _
      have e2 : y ⬝ᵥ (1 + l2Mat (R.ν n) (R.φ n) (R.r n u η)) *ᵥ y = ∑ i : Fin (n + 1), exp (ex 1 n u η i) * (y i * y i) := by
        rw [e1, ← diagonal_one, diagonal_add]
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2]
      simp only [dotProduct, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hexp n u hu η hη i).1 (mul_self_nonneg _),
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hexp n u hu η hη i).2 (mul_self_nonneg _)⟩
  have hspec : R.SpecOn (UU 1) (Metric.closedBall (0 : ℝ) 1) (exp (-2)) (exp 2) := Eventually.of_forall hspecA
  have hE : R.HE (UU 1) (Metric.closedBall (0 : ℝ) 1) := Eventually.of_forall fun n u hu η hη =>
    ept (mul_zero 1) h1 hu (hHe η hη)
  have hball0 : ∀ n, (0 : Fin 1 → ℝ) ∈ UU 1 n := fun n => by simp [UU]
  have hGb : ∀ n, ∀ u ∈ UU 1 n, ∀ η ∈ Metric.closedBall (0 : ℝ) 1, ∀ x : ℕ, ‖Gn n u η x‖ ≤ exp 2 * ww x :=
    fun n u hu η hη x => by
      rw [norm_Gn]; exact mul_le_mul_of_nonneg_right (hexp n u hu η hη x).2 (ww_pos _).le
  have hall : LkAll_56e cov R (VV 0) (UU (1 / 2)) (UU 1) (Metric.closedBall (0 : ℝ) 1) (Metric.closedBall (0 : ℝ) 1) := by
    refine
      { loc := ⟨hW, rfl, isDeriv, localM 1 0 _ h1, regL4 1 0 _, c2 1 0 _, eig⟩
        sets := ?_
        F1 := ⟨exp (-2), exp 2, exp_pos _, hspec⟩
        E := hE
        rmeas := fun _ _ _ => aesm _ _
        drmeas := fun _ _ _ => aesm _ _
        nuis := ⟨ww, 2, 1, Gn, exp 2, hf5 1 0 _, hw 1 0 _, fun _ => measurable_of_countable _, fun _ => aesm _ _, ?_,
          Eventually.of_forall fun _ _ _ _ _ => aesm _ _, Eventually.of_forall hGb, ?_, ?_, ?_⟩
        K := ?_
        B := fun η _ => ?_ }
    · refine ⟨fun n => ?_, UU_ball one_pos, UU_ball (by norm_num), ?_, isCompact_closedBall _ _, convex_closedBall _ _,
        Metric.mem_closedBall_self zero_le_one, ?_, subset_rfl, Metric.isClosed_closedBall,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
      · intro u hu v hv a b ha hb hab
        show |a * u 0 + b * v 0| * tn n ≤ 1
        have hu' : |u 0| * tn n ≤ 1 := hu
        have hv' : |v 0| * tn n ≤ 1 := hv
        have h2 : |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        calc _ ≤ (a * |u 0| + b * |v 0|) * tn n := mul_le_mul_of_nonneg_right h2 (tn_pos n).le
          _ = a * (|u 0| * tn n) + b * (|v 0| * tn n) := by ring
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
          _ = 1 := by linarith
      · filter_upwards [tn_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn u hu
        obtain ⟨k, hk, y, hy, hyk⟩ := hu
        have hy' : |y 0| * tn n ≤ 1 / 2 := hy
        have h2 : |u 0| ≤ |y 0| + 1 := by
          have h3 : |u 0 - y 0| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hk 0).1, (hk 0).2, (hyk 0).1, (hyk 0).2]
          have := abs_sub_abs_le_abs_sub (u 0) (y 0)
          linarith
        show |u 0| * tn n ≤ 1
        nlinarith [tn_pos n]
      · refine Set.Nonempty.mono interior_subset_intrinsicInterior ⟨0, ?_⟩
        rw [interior_closedBall _ one_ne_zero]
        exact Metric.mem_ball_self one_pos
    · refine Eventually.of_forall fun n u _ η _ x => HasFDerivAt.hasFDerivWithinAt ?_
      have h2 : HasFDerivAt (fun w : (Fin 1 → ℝ) × ℝ => ex 1 n w.1 w.2 x)
          (tn n • p0.comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ) + ww x • ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ) (u, η) := by
        have a1 := ((p0.comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).hasFDerivAt (x := (u, η))).mul_const (tn n)
        have a2 := ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).hasFDerivAt (x := (u, η))).mul_const (ww x)
        have a3 := a1.add a2
        refine a3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp [ex]
      refine (h2.exp.sub_const 1).congr_fderiv ?_
      ext v
      · simp [Gn, hR, rep]; ring
      · simp [Gn, hR, rep]
    · refine Eventually.of_forall fun n x => Continuous.continuousOn ?_
      show Continuous fun w : (Fin 1 → ℝ) × ℝ => (exp (ex 1 n w.1 w.2 x) * tn n) • p0
      unfold ex; fun_prop
    · refine Eventually.of_forall fun n x => Continuous.continuousOn ?_
      show Continuous fun w : (Fin 1 → ℝ) × ℝ => (exp (ex 1 n w.1 w.2 x) * ww x) • ContinuousLinearMap.id ℝ ℝ
      unfold ex; fun_prop
    · refine Eventually.of_forall fun n η hη x a => ⟨tn n • Gn n 0 η x, ?_, ?_⟩
      · have e1 : (fun e => R.dr n a 0 e x) = fun e => exp (ex 1 n 0 e x) * tn n := funext fun e => by
          show ((exp (ex 1 n 0 e x) * tn n) • p0) (Pi.single a 1) = _
          rw [Subsingleton.elim a 0]; simp
        rw [e1]
        exact ((hasEta n 0 η x).mul_const (tn n)).hasFDerivWithinAt
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tn_pos n)]
        calc _ ≤ tn n * (exp 2 * ww x) := mul_le_mul_of_nonneg_left (hGb n 0 (hball0 n) η hη x) (tn_pos n).le
          _ = _ := by show _ = exp 2 * tn n * ww x; ring
    · -- (K)
      set kl := 2 * ((exp 2) ^ 2 * (Real.sqrt (exp (-2))⁻¹ + 1) ^ 2) with hkl
      have hkl0 : 0 < kl := by positivity
      refine ⟨exp (-2) ^ 2 / kl, 0, by positivity, Eventually.of_forall fun n u hu => Or.inr ?_⟩
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have hu' : u ∈ UU 1 n := by
        have h3 : |u 0| * tn n ≤ 1 / 2 := hu
        show |u 0| * tn n ≤ 1
        linarith
      rw [cov.toReal_klDiv_eq_klM n u, sub_zero, cov.klM_eq_klPart_l2Mat hW rfl n u cov.η₀]
      have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := Metric.mem_closedBall_self zero_le_one
      have hge := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u 0)) (exp_pos (-2))
        (hspecA n u hu' 0 h0)
      have hdd : l2Mat (R.ν n) (R.φ n) (R.r n u 0) = Matrix.diagonal fun i : Fin (n + 1) => exp (ex 1 n u 0 i) - 1 := l2Mat_eq n _
      have htr : (l2Mat (R.ν n) (R.φ n) (R.r n u 0) * l2Mat (R.ν n) (R.φ n) (R.r n u 0)).trace =
          ((n : ℝ) + 1) * (exp (u 0 * tn n) - 1) ^ 2 := by
        rw [hdd, diagonal_mul_diagonal, trace_diagonal]
        simp [ex, sq]
      rw [htr] at hge
      refine le_trans ?_ hge
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hkl0.le
      -- `|e^s - 1| ≥ e^{-2}|s|` for `|s| ≤ 1`
      set s := u 0 * tn n with hs
      have hs1 : |s| ≤ 1 := by rw [hs, abs_mul, abs_of_pos (tn_pos n)]; exact hu'
      have hlow : exp (-2) ^ 2 * s ^ 2 ≤ (exp s - 1) ^ 2 := by
        rw [← mul_pow, ← sq_abs (exp s - 1), ← sq_abs (exp (-2) * s)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_mul, abs_of_pos (exp_pos _)]
        have he2 : exp (-2) ≤ exp (-1) := exp_le_exp.2 (by norm_num)
        rcases le_total 0 s with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [add_one_le_exp s])]
          have : exp (-2) ≤ 1 := exp_le_one_iff.2 (by norm_num)
          nlinarith [add_one_le_exp s]
        · have h5 : exp s ≤ 1 := exp_le_one_iff.2 h
          rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
          have h6 := add_one_le_exp (-s)
          have h7 : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
          have h8 : exp (-1) ≤ exp s := exp_le_exp.2 (abs_le.1 hs1).1
          have h9 := exp_pos s
          nlinarith
      have hn2 : ‖u‖ ^ 2 = ((n : ℝ) + 1) * s ^ 2 := by
        have e1 : ‖u‖ = |u 0| := by
          refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) (norm_le_pi_norm u 0)
          rw [Subsingleton.elim i 0]; exact le_rfl
        rw [e1, sq_abs, hs, mul_pow, tn_sq]; field_simp
      rw [hn2]
      calc _ = ((n : ℝ) + 1) * (exp (-2) ^ 2 * s ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    · obtain ⟨R', V', a1, a2, a3, a4, a5, -⟩ := base η
      exact ⟨R', V', a1, a2, a3, a4, a5⟩
  refine ⟨hall, hf2 1 0 _ h1 hHe, fun n u η i l => (nu_int n _).1, fun _ _ _ _ => aesm _ _,
    Eventually.of_forall fun n A _ g _ => (nu_int n _).1.restrict, fun η _ => base η, ?_⟩
  refine ⟨ww, 2, 1, fun n η x => Gn n 0 η x, fun n η x => (Gn n 0 η x).smulRight ((ww x) • ContinuousLinearMap.id ℝ ℝ), exp 2,
    hf5 1 0 _, hw 1 0 _, fun _ => measurable_of_countable _, fun _ => aesm _ _, Eventually.of_forall fun n =>
      ⟨fun η hη x => ⟨((hasEta n 0 η x).sub_const 1).hasFDerivWithinAt, ?_, hGb n 0 (hball0 n) η hη x, ?_⟩, fun x => ?_,
        fun η _ => ⟨aesm _ _, aesm _ _⟩⟩⟩
  · refine HasFDerivAt.hasFDerivWithinAt ?_
    have h2 := ((hasEta n 0 η x).mul_const (ww x)).smul_const (ContinuousLinearMap.id ℝ ℝ)
    refine h2.congr_fderiv ?_
    ext; simp; ring
  · have h3 := hGb n 0 (hball0 n) η hη x
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_pos (ww_pos _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ww_le _)).trans h3
  · refine Continuous.continuousOn ?_
    have : (fun e : ℝ => (Gn n 0 e x).smulRight ((ww x) • ContinuousLinearMap.id ℝ ℝ)) =
        fun e => (exp (ex 1 n 0 e x) * ww x) •
          (ContinuousLinearMap.id ℝ ℝ).smulRight ((ww x) • ContinuousLinearMap.id ℝ ℝ) := by
      funext e; ext; simp [Gn]
    rw [this]
    unfold ex; fun_prop

end MLEJets.Bridge.Wit57e
#print axioms MLEJets.Bridge.Wit57e.lkFull_witness_57e
