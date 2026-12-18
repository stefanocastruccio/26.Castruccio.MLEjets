import GaussianLean.Tapers.SpectralAsymp
import GaussianLean.Tapers.GridCross

/-!
# `gd-lem:taperc`(3): the Gram matrix of tapered exponentials at lattice frequencies

For `f` with Assumption `ass:tr-density`(i)–(ii), a nonzero real taper `χ` supported in a cube of side `L`,
`Λ = (2π/L)ℤ^d` (`lat L n`), `ũ_k = q_k/‖q_k‖`, `q_k = 𝓕χ(·-k)` in `L²(f)`, with Gram entries
`G̃(k,l) = ⟨ũ_l, ũ_k⟩ = qinner f 𝓕χ k l/(‖q_k‖‖q_l‖)` (`gramT`), so that `‖∑_l c_l ũ_l‖² = ∑_{k,l} c̄_k c_l G̃(k,l)`:

* `chat_decay`: `|ĉ(m)| ≤ C_M (1+|m|)^{-M}`;
* `quad_le_of_rowsum`: Schur's test for quadratic forms, `|∑ c̄_k c_l E_{kl}| ≤ r ∑|c_k|²` if `|E_{kl}| ≤ φ(k,l)`,
  `φ` symmetric with row sums `≤ r`;
* `gram_op_asymp`: **`gd-lem:taperc`(3)**: for every `η > 0` there is `ρ` such that for every finite
  `𝒦 ⊂ Λ ∩ {|k| ≥ ρ}` and every `c`, `|∑ c̄_k c_l G̃(k,l)| ≤ (L^d B²/∫χ² + η)|c|²` for every `B ≥ sup|χ|`; i.e.
  `‖G̃‖_op ≤ L^d sup χ²/∫χ² + o(1)`. Proof as in the paper: `T_{kl} = ĉ(l-k)/ĉ(0)` is a section of the Laurent operator
  (`taper_laurent_normalized`), and Schur's test for `G̃ - T` split at `|k-l| = R'` (`qinner_asymp`,
  `qinner_normalized_le`, `chat_decay`, `lattice_sep_sum`).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper
open scoped Real
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Normalized Gram entries `⟨ũ_l, ũ_k⟩`. -/
def gramT (f : E → ℝ) (χ : E → ℝ) (k l : E) : ℂ :=
  qinner f (angFT (cplx χ)) k l /
    ((Real.sqrt (qnorm f (angFT (cplx χ)) k * qnorm f (angFT (cplx χ)) l) : ℝ) : ℂ)

/-- `|ĉ(m)| ≤ C_M (1+|m|)^{-M}`. -/
lemma chat_decay {χ : E → ℝ} (hχ : IsTaper χ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ m : E, ‖chat χ m‖ ≤ C * (1 + ‖m‖) ^ (-M) := by
  obtain ⟨C, hC, h⟩ := hχ.sq.cplx.rapidDecay M
  exact ⟨C, hC, fun m => by rw [chat_eq_angFT]; simpa using h (-m)⟩

/-- **Schur's test** for a quadratic form on a finite set. -/
lemma quad_le_of_rowsum {ι : Type*} (S : Finset ι) (Em : ι → ι → ℂ) (φ : ι → ι → ℝ) (r : ℝ)
    (hE : ∀ k ∈ S, ∀ l ∈ S, ‖Em k l‖ ≤ φ k l) (hsym : ∀ k l, φ k l = φ l k)
    (hrow : ∀ k ∈ S, ∑ l ∈ S, φ k l ≤ r) (c : ι → ℂ) :
    ‖∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * Em k l‖ ≤ r * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hφ0 : ∀ k ∈ S, ∀ l ∈ S, 0 ≤ φ k l := fun k hk l hl => (norm_nonneg _).trans (hE k hk l hl)
  have h1 : ‖∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * Em k l‖ ≤
      ∑ k ∈ S, ∑ l ∈ S, (‖c k‖ ^ 2 * φ k l + ‖c l‖ ^ 2 * φ k l) / 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l hl => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have := hE k hk l hl
    have := hφ0 k hk l hl
    calc ‖c k‖ * ‖c l‖ * ‖Em k l‖ ≤ ‖c k‖ * ‖c l‖ * φ k l := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖c k‖ - ‖c l‖)]
  refine h1.trans ?_
  have hA : ∑ k ∈ S, ∑ l ∈ S, ‖c k‖ ^ 2 * φ k l ≤ r * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrow k hk) (sq_nonneg _)
  have hB : ∑ k ∈ S, ∑ l ∈ S, ‖c l‖ ^ 2 * φ k l ≤ r * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [hsym _ _]
    exact hA
  have e : ∑ k ∈ S, ∑ l ∈ S, (‖c k‖ ^ 2 * φ k l + ‖c l‖ ^ 2 * φ k l) / 2 =
      (∑ k ∈ S, ∑ l ∈ S, ‖c k‖ ^ 2 * φ k l + ∑ k ∈ S, ∑ l ∈ S, ‖c l‖ ^ 2 * φ k l) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  rw [e]; linarith

set_option maxHeartbeats 2000000 in
/-- **`gd-lem:taperc`(3)**: `‖G̃‖_op ≤ L^d sup χ²/∫χ² + o(1)` for the Gram matrix of `(ũ_k)_{k∈𝒦}`,
`𝒦 ⊂ Λ ∩ {|k| ≥ ρ}` finite, as `ρ → ∞` (quadratic-form statement, any `B ≥ sup|χ|`). -/
theorem gram_op_asymp {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hii : SlowVar f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (hsupp : Function.support χ ⊆ cube a L) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n‖) →
      ∀ B : ℝ, (∀ x, |χ x| ≤ B) → ∀ c : (Fin d → ℤ) → ℂ,
      ‖∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * gramT f χ (lat L k) (lat L l)‖ ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  intro η hη
  have hcχ : Continuous χ := hχ.smooth.continuous
  set I2 := ∫ x, χ x ^ 2
  have hI2 : 0 < I2 := by
    have hN0 := integral_norm_sq_chiHat_pos hχ hne
    rw [integral_norm_sq_chiHat hχ] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  set M : ℝ := (d : ℝ) + 2
  have hM : 0 ≤ M := by positivity
  obtain ⟨C1, hC1, hfar1⟩ := qinner_normalized_le hf hχ.cplx hne' M hM
  obtain ⟨C3, hC3, hcd⟩ := chat_decay hχ M
  set C4 := C1 + C3 / I2
  have hC4 : 0 ≤ C4 := by positivity
  obtain ⟨Cs, hCs, hsep⟩ := lattice_sep_sum (d := d) (M := M - 1) (by simp only [M]; linarith)
  set aL := 2 * π / L
  have haL : 0 < aL := by positivity
  set Ct := C4 * (Cs * aL ^ (-(M - 1)))
  have hCt : 0 ≤ Ct := by positivity
  set R' := 2 * Ct / η + 1
  have hR' : 0 < R' := by positivity
  set Q := (R' * L / π + 1) ^ d
  have hQ : 0 ≤ Q := by positivity
  set η3 := min 1 (η / (2 * (Q + 1)))
  have hη3 : 0 < η3 := lt_min one_pos (by positivity)
  have hη3Q : η3 * Q ≤ η / 2 := by
    have : η3 ≤ η / (2 * (Q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨ρ, hρ⟩ := qinner_asymp hf hii hχ hne R' hR'.le η3 hη3
  refine ⟨ρ, fun S hS B hB c => ?_⟩
  have hdiff : ∀ k l : Fin d → ℤ, lat L k - lat L l = lat L (k - l) := fun k l => (lat_sub L l k).symm
  -- the Laurent section and the error matrix
  obtain ⟨Tm, hTm⟩ : ∃ Tm : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      Tm = fun k l => chat χ (lat L l - lat L k) / chat χ 0 := ⟨_, rfl⟩
  obtain ⟨Em, hEm⟩ : ∃ Em : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      Em = fun k l => gramT f χ (lat L k) (lat L l) - Tm k l := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ, φ = fun k l =>
      if ‖lat L (k - l)‖ ≤ R' then η3 else C4 * (1 + ‖lat L (k - l)‖) ^ (-M) := ⟨_, rfl⟩
  have hφsym : ∀ k l, φ k l = φ l k := by
    intro k l
    have : ‖lat L (k - l)‖ = ‖lat L (l - k)‖ := by rw [← hdiff, ← hdiff, norm_sub_rev]
    rw [hφ]; dsimp only; rw [this]
  have hEφ : ∀ k ∈ S, ∀ l ∈ S, ‖Em k l‖ ≤ φ k l := by
    intro k hk l hl
    rw [hφ, hEm, hTm]
    dsimp only
    by_cases hkl : ‖lat L (k - l)‖ ≤ R'
    · rw [ite_eq_left hkl]
      have := hρ (lat L k) (lat L l) (hS k hk) (by rw [hdiff]; exact hkl)
      unfold gramT
      exact this
    · rw [ite_eq_right hkl]
      push Not at hkl
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖gramT f χ (lat L k) (lat L l)‖ ≤ C1 * (1 + ‖lat L (k - l)‖) ^ (-M) := by
        have := hfar1 (lat L k) (lat L l)
        rw [hdiff] at this
        rw [gramT, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact this
      have h2 : ‖chat χ (lat L l - lat L k) / chat χ 0‖ ≤ C3 / I2 * (1 + ‖lat L (k - l)‖) ^ (-M) := by
        rw [norm_div, chat_zero, Complex.norm_real, Real.norm_of_nonneg hI2.le, div_le_iff₀ hI2]
        have h3 := hcd (lat L l - lat L k)
        have h4 : ‖lat L l - lat L k‖ = ‖lat L (k - l)‖ := by rw [norm_sub_rev, hdiff]
        rw [h4] at h3
        calc ‖chat χ (lat L l - lat L k)‖ ≤ C3 * (1 + ‖lat L (k - l)‖) ^ (-M) := h3
          _ = C3 / I2 * (1 + ‖lat L (k - l)‖) ^ (-M) * I2 := by field_simp
      calc ‖gramT f χ (lat L k) (lat L l)‖ + ‖chat χ (lat L l - lat L k) / chat χ 0‖
          ≤ C1 * (1 + ‖lat L (k - l)‖) ^ (-M) + C3 / I2 * (1 + ‖lat L (k - l)‖) ^ (-M) := add_le_add h1 h2
        _ = C4 * (1 + ‖lat L (k - l)‖) ^ (-M) := by simp only [C4]; ring
  have hinj : ∀ (k : Fin d → ℤ) (T : Finset (Fin d → ℤ)), Set.InjOn (fun l => k - l) (T : Set (Fin d → ℤ)) :=
    fun k T x _ y _ hxy => sub_right_injective hxy
  have hrow : ∀ k ∈ S, ∑ l ∈ S, φ k l ≤ η := by
    intro k _
    set Sn := S.filter fun l => ‖lat L (k - l)‖ ≤ R'
    set Sf := S.filter fun l => ¬ ‖lat L (k - l)‖ ≤ R'
    rw [← Finset.sum_filter_add_sum_filter_not S (fun l => ‖lat L (k - l)‖ ≤ R')]
    have hn : ∑ l ∈ Sn, φ k l ≤ η / 2 := by
      have hcard : (Sn.card : ℝ) ≤ Q := by
        rw [← Finset.card_image_of_injOn (hinj k Sn)]
        refine card_lat_le_of_norm_le hL hR'.le fun m hm => ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_filter.mp hl).2
      calc ∑ l ∈ Sn, φ k l = ∑ l ∈ Sn, η3 :=
            Finset.sum_congr rfl fun l hl => by rw [hφ]; dsimp only; rw [ite_eq_left (Finset.mem_filter.mp hl).2]
        _ = Sn.card * η3 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Q * η3 := by gcongr
        _ ≤ η / 2 := by linarith
    have hf' : ∑ l ∈ Sf, φ k l ≤ η / 2 := by
      have hpt : ∀ l ∈ Sf, φ k l ≤ C4 * ((1 + R') ^ (-(1 : ℝ)) * (1 + ‖lat L (k - l)‖) ^ (-(M - 1))) := by
        intro l hl
        have hl' := (Finset.mem_filter.mp hl).2
        rw [hφ]; dsimp only; rw [ite_eq_right hl']
        push Not at hl'
        set y := 1 + ‖lat L (k - l)‖
        have hy : 1 + R' < y := by simp only [y]; linarith
        have hy0 : 0 < y := by linarith
        have e : y ^ (-M) = y ^ (-(1 : ℝ)) * y ^ (-(M - 1)) := by rw [← Real.rpow_add hy0]; ring_nf
        rw [e]
        have : y ^ (-(1 : ℝ)) ≤ (1 + R') ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hy.le (by norm_num)
        have : 0 ≤ y ^ (-(M - 1)) := (Real.rpow_pos_of_pos hy0 _).le
        gcongr
      have hlat : ∑ l ∈ Sf, (1 + ‖lat L (k - l)‖) ^ (-(M - 1)) ≤ Cs * aL ^ (-(M - 1)) := by
        rw [← Finset.sum_image (f := fun m => (1 + ‖lat L m‖) ^ (-(M - 1))) (hinj k Sf)]
        have h0 : (0 : Fin d → ℤ) ∉ Sf.image (fun l => k - l) := by
          intro hm
          obtain ⟨l, hl, hl0⟩ := Finset.mem_image.mp hm
          have := (Finset.mem_filter.mp hl).2
          rw [hl0] at this
          apply this
          have : lat L (0 : Fin d → ℤ) = 0 := by ext i; simp [lat]
          rw [this, norm_zero]; exact hR'.le
        have := hsep aL haL _ h0
        simpa only [lat_eq] using this
      have hR1 : (1 + R') ^ (-(1 : ℝ)) ≤ 1 / R' := one_add_rpow_neg_one_le hR'
      calc ∑ l ∈ Sf, φ k l ≤ ∑ l ∈ Sf, C4 * ((1 + R') ^ (-(1 : ℝ)) * (1 + ‖lat L (k - l)‖) ^ (-(M - 1))) :=
            Finset.sum_le_sum hpt
        _ = C4 * (1 + R') ^ (-(1 : ℝ)) * ∑ l ∈ Sf, (1 + ‖lat L (k - l)‖) ^ (-(M - 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ C4 * (1 + R') ^ (-(1 : ℝ)) * (Cs * aL ^ (-(M - 1))) := by
            have : 0 ≤ (1 + R') ^ (-(1 : ℝ)) := (Real.rpow_pos_of_pos (by linarith) _).le
            gcongr
        _ = (1 + R') ^ (-(1 : ℝ)) * Ct := by simp only [Ct]; ring
        _ ≤ 1 / R' * Ct := by gcongr
        _ ≤ η / 2 := by
            rw [one_div_mul_eq_div, div_le_iff₀ hR']
            simp only [R']
            rw [mul_add, mul_one, mul_div_assoc']
            have : η / 2 * (2 * Ct) / η = Ct := by field_simp
            rw [this]; linarith
    linarith
  have hE := quad_le_of_rowsum S Em φ η hEφ hφsym hrow c
  obtain ⟨r, hr, hr0, hrle⟩ := taper_laurent_normalized a hL hcχ hB hsupp hI2 S c
  have hsplit : ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * gramT f χ (lat L k) (lat L l) =
      (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * Tm k l) +
        ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * Em k l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hEm]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hT : ‖∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * Tm k l‖ ≤
      L ^ d * B ^ 2 / I2 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    rw [hTm]; dsimp only
    rw [hr, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hrle
  rw [add_mul]
  exact add_le_add hT hE

end GaussianLean.TaperGrid
