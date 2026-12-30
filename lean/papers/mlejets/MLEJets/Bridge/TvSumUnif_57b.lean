import MLEJets.KLIntPaper
import MLEJets.TVSumPower
import GaussianLean.Tapers.SparseGram
import MLEJets.Bridge.Design_57b
import MLEJets.Bridge.LemTvGenericPaper_57b

/-!
# Tapered exponentials in `L²(f)` and `lem:tv-sum`(a), (b) with constants uniform in `f`

* `tv_sum_ek_unif_57b`, `tv_sum_b_unif_57b`: `tv_sum_ek`, `lem_tv_sum_b` with `C` depending on `C_f`, `M_f` only through the class
  (the paper: "the constants depend only on `C_f, M_f, C_*, d, χ`");
* `qL_57b f χ k = ũ_k = q_k/‖q_k‖ ∈ L²(f)`, `q_k = 𝓕χ(·-k)`: unit vectors, `e_k(g)` is `ekC`, Gram matrix `gramT`,
  `‖G̃‖_op ≤ L^d sup χ²/∫χ² + o(1)` (`gram_qL_57b`), and the constant `κ_Uϖ⁻¹` (`kappa_asymp_57b`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TV57b

open MeasureTheory Set GaussianLean.Taper GaussianLean GaussianLean.R1
open scoped InnerProductSpace ComplexConjugate ENNReal

section Ek

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `tv_sum_ek` with `C` uniform over the densities with ratio constants `C_f`, `M_f`. -/
theorem tv_sum_ek_unif_57b {Cf Mf : ℝ} (hCf0 : 0 < Cf) {χ : V → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) {a : ℝ} (ha : Mf + (Module.finrank ℝ V : ℝ) / 2 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V → ℝ, DensityRatio f Cf Mf → ∀ (K : Set V) (c : ℝ) (g' m o : V → ℝ) (Cs : ℝ), EnvSys K g' m o Cs →
      ∀ k ∈ K, ∀ R : ℝ, 0 ≤ R → 2 * R ≤ ‖k‖ →
        ekC f χ (fun ω => c + g' ω) k ≤ R * o k + C * tauR (angFT (cplx χ)) a R * m k := by
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨c0, hc0, hlow⟩ := qnorm_ge_uniform hχ.cplx hne' hCf0
  set G := angFT (cplx χ)
  have hG := hχ.cplx.rapidDecay
  have hc := hχ.cplx.continuous_angFT
  set τ0 := tauR G a (-1)
  have hτ0 : 0 ≤ τ0 := tauR_nonneg _ _ _
  refine ⟨Cf * τ0 / c0, by positivity, fun f hf K c g' m o Cs henv k hk R hR hRk => ?_⟩
  have hlow := hlow f hf
  have hCf := hf.one_le_Cf
  have hfk := hf.pos k
  have hq : 0 < qnorm f G k := lt_of_lt_of_le (by positivity) (hlow k)
  have hnear : ∀ ω, ‖ω - k‖ ≤ R → |g' ω - g' k| ≤ R * o k := by
    intro ω hω
    refine (henv.s2 k hk ω (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right hω (henv.o_nonneg k)
  have hmain := ek_le hf hG hc ha k hR (henv.o_nonneg k) (henv.m_nonneg k) hnear (henv.s1b k hk)
  have e : ∀ ω, (c + g' ω) - (c + g' k) = g' ω - g' k := fun ω => by ring
  unfold ekC
  simp only [e]
  rw [div_le_iff₀ hq]
  refine hmain.trans ?_
  have hτ := tauR_nonneg G a R
  have hm := henv.m_nonneg k
  have h1 : Cf * f k * m k * (τ0 * tauR G a R) ≤ Cf * τ0 / c0 * tauR G a R * m k * qnorm f G k := by
    have h2 : f k ≤ qnorm f G k / c0 := by rw [le_div_iff₀ hc0]; linarith [hlow k]
    have : Cf * τ0 / c0 * tauR G a R * m k * qnorm f G k = Cf * (qnorm f G k / c0) * m k * (τ0 * tauR G a R) := by
      ring
    rw [this]; gcongr
  nlinarith

end Ek

variable {d : ℕ}

/-- **`lem:tv-sum`(b)** on the concrete lattice cells, with `C` depending only on `C_f`, `M_f`, `C_*`, `d`, `χ`. -/
theorem tv_sum_b_unif_57b {Cf Mf : ℝ} (hCf : 0 < Cf) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {aτ : ℝ}
    (ha : Mf + (d : ℝ) / 2 ≤ aτ) (Cs : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, DensityRatio f Cf Mf → ∀ (L ρ K R : ℝ), 0 < L → 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ →
      ∀ (c : ℝ) (g' m o : EuclideanSpace ℝ (Fin d) → ℝ), Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ K) g' m o Cs →
      ∀ (σ : (Fin d → ℤ) → ℝ) (dk : EuclideanSpace ℝ (Fin d) → ℝ) (ε' : ℝ),
      (∀ n ∈ annIdx d (2 * Real.pi / L) ρ K, |σ n - (c + g' (lcPt d (2 * Real.pi / L) n))| ≤
        ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) n) + dk (lcPt d (2 * Real.pi / L) n)) →
      (∀ k ∈ latK d (2 * Real.pi / L) ρ K, dk k ≤ ε' * m k) →
      (2 * Real.pi / L) ^ d * ∑ n ∈ annIdx d (2 * Real.pi / L) ρ K,
          (σ n - (c + g' (lcPt d (2 * Real.pi / L) n))) ^ 2 ≤
        C * ∫ ω in closedAnnulus (ρ / 2) (2 * K),
          (R ^ 2 * o ω ^ 2 + (tauR (angFT (cplx χ)) aτ R ^ 2 + ε' ^ 2) * m ω ^ 2) := by
  have ha' : Mf + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 ≤ aτ := by
    rw [finrank_euclideanSpace_fin]; exact ha
  obtain ⟨C0, hC0, hA⟩ := tv_sum_ek_unif_57b hCf hχ hne ha'
  set Cs' := max Cs 1 with hCs'
  have hCs'1 : 1 ≤ Cs' := le_max_right _ _
  set M := max 1 (C0 ^ 2)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : C0 ^ 2 ≤ M := le_max_right _ _
  refine ⟨6 * Cs' ^ 2 * M, by positivity, fun f hf L ρ K R hL hR hRρ hrρ hρ1 c g' m o hmm hom henv σ dk ε' hσ hdk => ?_⟩
  set a := 2 * Real.pi / L with ha_def
  have ha0 : 0 < a := by positivity
  have hsq := Real.sqrt_nonneg (d : ℝ)
  have hr : a * √d / 2 ≤ ρ / 2 := by nlinarith
  set τ := tauR (angFT (cplx χ)) aτ R
  have hτ : 0 ≤ τ := tauR_nonneg _ _ _
  set S := annIdx d a ρ K
  set B := (closedAnnulus (ρ / 2) (2 * K) : Set (EuclideanSpace ℝ (Fin d)))
  have hBc : IsCompact B := closedAnnulus_isCompact _ _
  have hB0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ B := zero_not_mem_closedAnnulus (by linarith)
  have hoi : IntegrableOn (fun ω => o ω ^ 2) B :=
    integrableOn_sq_of_comp volume hom henv.o_nonneg (fun ω k h => henv.o_le_mul_up ω k h) hBc hB0
  have hmi : IntegrableOn (fun ω => m ω ^ 2) B :=
    integrableOn_sq_of_comp volume hmm henv.m_nonneg (fun ω k h => henv.le_mul_up ω k h) hBc hB0
  have hbound : ∀ n ∈ S, |σ n - (c + g' (lcPt d a n))| ≤
      R * o (lcPt d a n) + (C0 * τ + |ε'|) * m (lcPt d a n) + 0 * 0 * 0 := by
    intro n hn
    have hk := lcPt_mem_latK hn
    have hkρ : ρ ≤ ‖lcPt d a n‖ := ((mem_annIdx ha0 n).1 hn).1
    have := hA f hf (latK d a ρ K) c g' m o Cs henv _ hk R hR (by linarith)
    have := hσ n hn
    have := hdk _ hk
    have hm := henv.m_nonneg (lcPt d a n)
    have : ε' * m (lcPt d a n) ≤ |ε'| * m (lcPt d a n) := mul_le_mul_of_nonneg_right (le_abs_self _) hm
    simp only [mul_zero, add_zero]
    nlinarith
  have key := TaperGrid.tv_gridsum_a volume S (latticeCell d a) (fun n _ => latticeCell_measurableSet a n)
    ((latticeCell_disjoint ha0).set_pairwise _) (A := B) (fun n hn ω hω => (cell_near_annIdx ha0 hr hn hω).2)
    (ν := a ^ d) (by positivity) (fun n _ => latticeCell_real_volume ha0 n)
    (fun n _ => latticeCell_volume_lt_top ha0 n) (lcPt d a) σ (fun ω => c + g' ω) o m
    henv.o_nonneg henv.m_nonneg hoi hmi (CR := R) (Cτ := C0 * τ + |ε'|) (Cs := Cs') (CM := 0) (Sinf := 0)
    (hM := 0) hR (by positivity) (by positivity) hbound
    (fun n hn ω hω => henv.o_le_mul_of_near (cell_near_annIdx ha0 hr hn hω).1)
    (fun n hn ω hω => henv.le_mul_of_near (cell_near_annIdx ha0 hr hn hω).1)
  · have hI1 : 0 ≤ ∫ ω in B, o ω ^ 2 := integral_nonneg fun ω => sq_nonneg _
    have hI2 : 0 ≤ ∫ ω in B, m ω ^ 2 := integral_nonneg fun ω => sq_nonneg _
    have hlin : ∫ ω in B, (R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2) =
        R ^ 2 * (∫ ω in B, o ω ^ 2) + (τ ^ 2 + ε' ^ 2) * ∫ ω in B, m ω ^ 2 := by
      rw [integral_add (hoi.const_mul _) (hmi.const_mul _), integral_const_mul, integral_const_mul]
    rw [hlin]
    have hq : (C0 * τ + |ε'|) ^ 2 ≤ 2 * M * (τ ^ 2 + ε' ^ 2) := by
      have h1 : (C0 * τ + |ε'|) ^ 2 ≤ 2 * (C0 ^ 2 * τ ^ 2) + 2 * ε' ^ 2 := by
        nlinarith [sq_nonneg (C0 * τ - |ε'|), sq_abs ε']
      have h2 : C0 ^ 2 * τ ^ 2 ≤ M * τ ^ 2 := mul_le_mul_of_nonneg_right hMC (sq_nonneg _)
      have h3 : ε' ^ 2 ≤ M * ε' ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM1
      nlinarith
    have hCs2 : 0 ≤ Cs' ^ 2 := sq_nonneg _
    have k2 : 3 * ((C0 * τ + |ε'|) ^ 2 * Cs' ^ 2 * (∫ ω in B, m ω ^ 2)) ≤
        6 * Cs' ^ 2 * M * ((τ ^ 2 + ε' ^ 2) * ∫ ω in B, m ω ^ 2) := by
      have := mul_le_mul_of_nonneg_right hq (mul_nonneg hCs2 hI2)
      nlinarith
    have k1 : 3 * (R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2)) ≤ 6 * Cs' ^ 2 * M * (R ^ 2 * ∫ ω in B, o ω ^ 2) := by
      have hX : 0 ≤ R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2) := by positivity
      calc 3 * (R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2)) ≤ 6 * (M * (R ^ 2 * Cs' ^ 2 * (∫ ω in B, o ω ^ 2))) := by
            nlinarith
        _ = _ := by ring
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at key
    nlinarith


/-! ### `ũ_k` in `L²(f)` -/

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ũ_k(ω) = 𝓕χ(ω-k)/‖q_k‖`. -/
def qF_57b (f : EuclideanSpace ℝ (Fin d) → ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ) (k ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((√(qnorm f (angFT (cplx χ)) k))⁻¹ : ℝ) : ℂ) * angFT (cplx χ) (ω - k)

/-- `ũ_k = q_k/‖q_k‖` as an element of `L²(f)`. -/
def qL_57b (f : EuclideanSpace ℝ (Fin d) → ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (nuF_57b f) :=
  open Classical in if h : MemLp (qF_57b f χ k) 2 (nuF_57b f) then h.toLp _ else 0

section QL

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)

include hf hχ hne

lemma qnorm_pos_57b (k : E) : 0 < qnorm f (angFT (cplx χ)) k := by
  have hne' : ∃ x, cplx χ x ≠ 0 := by obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨c, hc, h⟩ := qnorm_ge hf hχ.cplx hne'
  exact lt_of_lt_of_le (mul_pos hc (hf.pos k)) (h k)

lemma qF_cont_57b (k : E) : Continuous (qF_57b f χ k) :=
  continuous_const.mul (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const))

lemma qF_sq_57b (k ω : E) : ‖qF_57b f χ k ω‖ ^ 2 = ‖angFT (cplx χ) (ω - k)‖ ^ 2 / qnorm f (angFT (cplx χ)) k := by
  have h0 := qnorm_pos_57b hf hχ hne k
  rw [qF_57b, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h0.le]
  rw [div_eq_inv_mul]

lemma qF_memLp_57b (k : E) : MemLp (qF_57b f χ k) 2 (nuF_57b f) := by
  rw [memLp_two_iff_integrable_sq_norm (qF_cont_57b hf hχ hne k).aestronglyMeasurable, integrable_nuF_57b hf.pos hf.meas]
  refine ((hf.integrable_qnorm hχ.cplx.rapidDecay hχ.cplx.continuous_angFT k).div_const
    (qnorm f (angFT (cplx χ)) k)).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [qF_sq_57b hf hχ hne, smul_eq_mul]; ring

lemma qL_coe_57b (k : E) : qL_57b f χ k =ᵐ[nuF_57b f] qF_57b f χ k := by
  have h := qF_memLp_57b hf hχ hne k
  rw [qL_57b, dite_eq_left h]; exact h.coeFn_toLp

/-- `⟨ũ_k,ũ_l⟩ = G̃_{kl}` (`gramT`). -/
lemma inner_qL_57b (k l : E) : ⟪qL_57b f χ k, qL_57b f χ l⟫_ℂ = GaussianLean.TaperGrid.gramT f χ k l := by
  have hk := qnorm_pos_57b hf hχ hne k
  have hl := qnorm_pos_57b hf hχ hne l
  rw [L2.inner_def]
  have h1 : ∫ ω, ⟪qL_57b f χ k ω, qL_57b f χ l ω⟫_ℂ ∂(nuF_57b f) = ∫ ω, conj (qF_57b f χ k ω) * qF_57b f χ l ω ∂(nuF_57b f) := by
    refine integral_congr_ae ?_
    filter_upwards [qL_coe_57b hf hχ hne k, qL_coe_57b hf hχ hne l] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [h1, int_nuF_57b hf.pos hf.meas, GaussianLean.TaperGrid.gramT, qinner, Real.sqrt_mul hk.le, div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [qF_57b, map_mul, Complex.conj_ofReal, Complex.real_smul]
  push_cast
  rw [mul_inv]; ring

lemma norm_qL_57b (k : E) : ‖qL_57b f χ k‖ = 1 := by
  have h := inner_qL_57b hf hχ hne k k
  have hk := qnorm_pos_57b hf hχ hne k
  rw [GaussianLean.TaperGrid.gramT, GaussianLean.Taper.qinner_self, Real.sqrt_mul_self hk.le, div_self (by exact_mod_cast hk.ne'),
    inner_self_eq_norm_sq_to_K] at h
  have h2' : ((‖qL_57b f χ k‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h
  have h2 : ‖qL_57b f χ k‖ ^ 2 = 1 := Complex.ofReal_injective h2'
  nlinarith [norm_nonneg (qL_57b f χ k)]

/-- `e_k(g)` is the integral `ekC`. -/
lemma eK_qL_57b (g : E → ℝ) (k : E) : eK_57b g (g k) (qL_57b f χ k) = ekC f χ g k := by
  have hk := qnorm_pos_57b hf hχ hne k
  unfold eK_57b ekC
  rw [show ∀ x : ℝ, |x| / qnorm f (angFT (cplx χ)) k = |x / qnorm f (angFT (cplx χ)) k| from fun x => by
    rw [abs_div, abs_of_pos hk]]
  congr 1
  have h1 : ∫ ω, (g ω - g k) * ‖qL_57b f χ k ω‖ ^ 2 ∂(nuF_57b f) = ∫ ω, (g ω - g k) * ‖qF_57b f χ k ω‖ ^ 2 ∂(nuF_57b f) := by
    refine integral_congr_ae ?_
    filter_upwards [qL_coe_57b hf hχ hne k] with ω h1; rw [h1]
  rw [h1, int_nuF_57b hf.pos hf.meas, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [qF_sq_57b hf hχ hne, smul_eq_mul]; ring

/-- `∫g²f < ∞ ⇒ gũ_k ∈ L²(f)`. -/
lemma mem_qL_57b {g : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f ω) (k : E) :
    MemLp (mulF_57b g (qL_57b f χ k)) 2 (nuF_57b f) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ ω, ‖qF_57b f χ k ω‖ ≤ B := by
    obtain ⟨C, hC, h⟩ := hχ.cplx.rapidDecay 0
    refine ⟨|(√(qnorm f (angFT (cplx χ)) k))⁻¹| * C, fun ω => ?_⟩
    rw [qF_57b, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h (ω - k)
    simpa using this
  have hm : AEStronglyMeasurable (fun ω => ((g ω : ℝ) : ℂ)) (nuF_57b f) :=
    (Complex.measurable_ofReal.comp hg).aestronglyMeasurable
  have hg' : MemLp (fun ω => ((g ω : ℝ) : ℂ)) 2 (nuF_57b f) := by
    rw [memLp_two_iff_integrable_sq_norm hm, integrable_nuF_57b hf.pos hf.meas]
    refine hg2.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]; ring
  have h2 : MemLp (mulF_57b g (qF_57b f χ k)) 2 (nuF_57b f) := by
    refine hg'.of_le_mul (c := B) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Complex.measurable_ofReal.comp hg).mul (qF_cont_57b hf hχ hne k).measurable).aestronglyMeasurable
    · rw [mulF_57b, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB ω) (norm_nonneg _)
  refine h2.ae_eq ?_
  filter_upwards [qL_coe_57b hf hχ hne k] with ω h1
  simp only [mulF_57b, h1]

/-- **`‖G̃‖_op ≤ L^d sup χ²/∫χ² + o(1)`** as `ρ → ∞` for `𝒦 ⊂ Λ ∩ {|k| ≥ ρ}` (`gd-lem:taperc`(3)). -/
theorem gram_qL_57b (hii : SlowVar f) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) : ∀ η > 0, ∃ ρ : ℝ, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lcPt d (2 * Real.pi / L) n‖) →
      ‖gramOp_57b fun k : S => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖ ≤ L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := GaussianLean.TaperGrid.gram_op_asymp hf hii hχ hne a hL hsupp η hη
  refine ⟨ρ, fun S hS => ?_⟩
  set γ := L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η
  have hγ : 0 ≤ γ := by
    have : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun x => sq_nonneg _
    positivity
  rw [norm_gramOp_57b, ← Real.sq_sqrt hγ]
  refine pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun c => ?_) 2
  classical
  set c' : (Fin d → ℤ) → ℂ := fun n => if h : n ∈ S then c ⟨n, h⟩ else 0
  have hc' : ∀ k : S, c' k = c k := fun k => by simp [c']
  have h1 := hρ S hS B hB c'
  rw [← Finset.sum_coe_sort S, ← Finset.sum_coe_sort S] at h1
  simp only [← Finset.sum_coe_sort S, hc'] at h1
  have h2 : ((‖syn_57b (fun k : S => qL_57b f χ (lcPt d (2 * Real.pi / L) k)) c‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : S, ∑ l : S, conj (c k) * c l * GaussianLean.TaperGrid.gramT f χ (lat L k) (lat L l) := by
    have h3 : ∀ x : Lp ℂ 2 (nuF_57b f), ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h3, syn_apply_57b]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_qL_57b hf hχ hne]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, mul_comm (c l)]; rfl
  rw [← h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hγ, EuclideanSpace.norm_sq_eq]
  exact h1

/-- **The constant of `lem:tv-sum`(d)**: `κ_Uϖ⁻¹ ≥ ∫χ²/((2π)^d sup χ²){1 - C(ε_U+ε_W) - o(1)}` as `ρ → ∞`, uniformly in `K`,
`ε_U`, `ε_W` (`𝒦 ≠ ∅`; for `𝒦 = ∅` and `ε_U = ε_W = 0` the paper's `κ_U` is `+∞`, Lean's `0⁻¹` is `0`). -/
theorem kappa_asymp_57b (hii : SlowVar f) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η > 0, ∃ ρ₀ : ℝ, ∀ ρ Kb : ℝ, ρ₀ ≤ ρ → (annIdx d (2 * Real.pi / L) ρ Kb).Nonempty →
      ∀ εW εU : ℝ, 0 ≤ εW → 0 ≤ εU →
      (∫ x, χ x ^ 2) / ((2 * Real.pi) ^ d * ⨆ x, χ x ^ 2) * (1 - C * (εU + εW) - η) ≤
        kappaU εW εU ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖ *
          ((2 * Real.pi / L) ^ d)⁻¹ := by
  -- `S₂ = sup χ²`
  have hbd : BddAbove (Set.range fun x => χ x ^ 2) := by
    obtain ⟨C, hC⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
    refine ⟨C ^ 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hC x; rw [Real.norm_eq_abs] at this
    simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  set S2 := ⨆ x, χ x ^ 2 with hS2def
  have hle : ∀ x, χ x ^ 2 ≤ S2 := fun x => le_ciSup hbd x
  obtain ⟨x0, hx0⟩ := id hne
  have hS2 : 0 < S2 := lt_of_lt_of_le (by positivity) (hle x0)
  have hB : ∀ x, |χ x| ≤ √S2 := fun x => Real.abs_le_sqrt (hle x)
  have hBsq : √S2 ^ 2 = S2 := Real.sq_sqrt hS2.le
  have hI2 : 0 < ∫ x, χ x ^ 2 := by
    have hN0 := GaussianLean.TaperGrid.integral_norm_sq_chiHat_pos hχ hne
    rw [GaussianLean.TaperGrid.integral_norm_sq_chiHat hχ] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  set I2 := ∫ x, χ x ^ 2
  set γ0 := L ^ d * S2 / I2
  have hγ0 : 0 < γ0 := by positivity
  have hs : 0 < √γ0 := Real.sqrt_pos.2 hγ0
  refine ⟨2 + 2 / √γ0, by positivity, fun η hη => ?_⟩
  -- `η' = (η√γ₀/2)²`
  set η' := (η * √γ0 / 2) ^ 2
  have hη' : 0 < η' := by positivity
  have hsq : 2 * √η' / √γ0 = η := by
    rw [Real.sqrt_sq (by positivity)]; field_simp
  obtain ⟨ρ₀, hρ₀⟩ := gram_qL_57b hf hχ hne hii a hL hsupp hB η' hη'
  rw [hBsq] at hρ₀
  refine ⟨ρ₀, fun ρ Kb hρ hKne εW εU hW hU => ?_⟩
  have ha0 : 0 < 2 * Real.pi / L := by positivity
  have hG := hρ₀ (annIdx d (2 * Real.pi / L) ρ Kb) fun n hn => hρ.trans ((mem_annIdx ha0 n).1 hn).1
  set G := ‖gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)‖
  -- `‖G̃‖ ≥ 1`
  have hG1 : 1 ≤ G := by
    obtain ⟨n0, hn0⟩ := hKne
    have h1 := gramOp_entry_57b (fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)) ⟨n0, hn0⟩ ⟨n0, hn0⟩
    rw [inner_self_eq_norm_sq_to_K, norm_qL_57b hf hχ hne] at h1
    have h2 := (gramOp_57b fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) => qL_57b f χ (lcPt d (2 * Real.pi / L) k)).le_opNorm
      (EuclideanSpace.single ⟨n0, hn0⟩ 1)
    have h3 := PiLp.norm_apply_le (gramOp_57b (fun k : ↥(annIdx d (2 * Real.pi / L) ρ Kb) =>
      qL_57b f χ (lcPt d (2 * Real.pi / L) k)) (EuclideanSpace.single ⟨n0, hn0⟩ 1)) ⟨n0, hn0⟩
    rw [h1] at h3
    simp at h2 h3
    exact h3.trans h2
  -- `κ_U` is decreasing in `‖G̃‖`
  have hmono : kappaU εW εU (γ0 + η') ≤ kappaU εW εU G := by
    unfold kappaU
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 0 < √G := Real.sqrt_pos.2 (by linarith)
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := Real.sqrt_le_sqrt hG
    linarith
  have hϖ : 0 ≤ ((2 * Real.pi / L) ^ d)⁻¹ := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmono hϖ)
  rw [kappaU_div_cell (d := d) hL hI2 hS2 εW εU (γ0 + η')]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_or_gt εW 1 with hW1 | hW1
  · have := kappaU_ratio_ge hγ0 hη'.le hU hW hW1
    rw [hsq] at this; exact this
  · have h1 : 0 ≤ 2 / √γ0 := by positivity
    have h2 : 1 < (2 + 2 / √γ0) * (εU + εW) := by nlinarith
    have h3 : 0 ≤ γ0 * kappaU εW εU (γ0 + η') := mul_nonneg hγ0.le (by unfold kappaU; positivity)
    linarith

omit hf hχ hne in
/-- **`lem:tv-sum`(a)-(c) for numbers `σ_k` with `|σ_k - g(k)| ≤ e_k(g) + ε'm(k)`**, constants uniform in `f`. -/
theorem tv_core_57b {Cf Mf : ℝ} (hCf : 0 < Cf) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (Cs L : ℝ) (hL : 0 < L) :
    ∃ Ca Cb Cc : ℝ, 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ f : E → ℝ, DensityRatio f Cf Mf → ∀ (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ →
      2 * (√d * (2 * Real.pi / L)) ≤ ρ → 1 ≤ ρ → ∀ (c ε' : ℝ) (g' m o : E → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / L) ρ Kb) g' m o Cs → ∀ σ : ↥(annIdx d (2 * Real.pi / L) ρ Kb) → ℝ,
      (∀ k, |σ k - (c + g' (lcPt d (2 * Real.pi / L) k))| ≤ ekC f χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / L) k) +
        ε' * m (lcPt d (2 * Real.pi / L) k)) →
      (∀ k, |σ k - (c + g' (lcPt d (2 * Real.pi / L) k))| ≤ Ca * (R * o (lcPt d (2 * Real.pi / L) k) +
        tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R * m (lcPt d (2 * Real.pi / L) k)) + ε' * m (lcPt d (2 * Real.pi / L) k)) ∧
      TvSumBC ((2 * Real.pi / L) ^ d) σ (fun k => c + g' (lcPt d (2 * Real.pi / L) k))
        (fun k => c + g' (lcPt d (2 * Real.pi / L) k)) (∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2)
        (ElatC d Cc (√d * (2 * Real.pi / L)) ρ Kb c m o)
        (EdiagC d Cb R (tauR (angFT (cplx χ)) (2 * Mf + 2 * d) R) ε' ρ Kb m o) := by
  rcases le_or_gt 0 Mf with hMf | hMf
  swap
  · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun f hf => absurd hf.Mf_nonneg (not_le.2 hMf)⟩
  have ha : Mf + (d : ℝ) / 2 ≤ 2 * Mf + 2 * d := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have ha' : Mf + (Module.finrank ℝ E : ℝ) / 2 ≤ 2 * Mf + 2 * d := by rw [finrank_euclideanSpace_fin]; exact ha
  obtain ⟨C0, hC0, hA⟩ := tv_sum_ek_unif_57b (V := E) hCf hχ hne ha'
  obtain ⟨Cb, hCb, hb⟩ := tv_sum_b_unif_57b (d := d) hCf hχ hne ha Cs
  obtain ⟨Cc, hCc, hc⟩ := lem_tv_sum_c (d := d) Cs L hL
  refine ⟨max 1 C0, Cb, Cc, by positivity, hCb, hCc,
    fun f hf ρ Kb R hR hRρ hrρ hρ1 c ε' g' m o hgm hmm hom henv σ hσ => ⟨fun k => ?_, ?_, ?_⟩⟩
  · have ha0 : 0 < 2 * Real.pi / L := by positivity
    have hk := lcPt_mem_latK k.2
    have hkρ : ρ ≤ ‖lcPt d (2 * Real.pi / L) k‖ := ((mem_annIdx ha0 k.1).1 k.2).1
    have h1 := hA f hf _ c g' m o Cs henv _ hk R hR (by linarith)
    have h2 := mul_nonneg hR (henv.o_nonneg (lcPt d (2 * Real.pi / L) k))
    have h3 := mul_nonneg (tauR_nonneg (angFT (cplx χ)) (2 * Mf + 2 * d) R) (henv.m_nonneg (lcPt d (2 * Real.pi / L) k))
    have h4 := mul_le_mul_of_nonneg_right (le_max_left 1 C0) h2
    have h5 := mul_le_mul_of_nonneg_right (le_max_right 1 C0) h3
    have := hσ k
    nlinarith
  · have hb' := hb f hf L ρ Kb R hL hR hRρ hrρ hρ1 c g' m o hmm hom henv
      (fun n => if h : n ∈ annIdx d (2 * Real.pi / L) ρ Kb then σ ⟨n, h⟩ else 0) (fun ω => ε' * m ω) ε'
      (fun n hn => by rw [dite_eq_left hn]; exact hσ ⟨n, hn⟩) (fun _ _ => le_rfl)
    rw [EdiagC]
    refine le_trans (le_of_eq ?_) hb'
    congr 1
    rw [← Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left k.2]
  · have hc' := hc ρ Kb hrρ hρ1 c g' m o hgm hmm hom henv
    rw [ElatC, latN]
    refine le_trans hc' (le_of_eq ?_)
    congr 1
    exact (Finset.sum_coe_sort (annIdx d (2 * Real.pi / L) ρ Kb)
      fun n => (c + g' (lcPt d (2 * Real.pi / L) n)) ^ 2).symm

end QL

end MLEJets.TV57b
