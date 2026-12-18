import GaussianLean.Poisson.Torus
import GaussianLean.Tapers.Fourier

/-!
# Poisson summation in `ℝ^d` II: Euclidean space, decay hypotheses, angular convention (route 4 library)

On `E = EuclideanSpace ℝ ι` (`ι` finite, `d = card ι`), with integer points `zE m`, `m ∈ ℤ^ι`, and the paper's angular
transform `angFT g ξ = ∫ g(x) e^{i⟨x,ξ⟩} dx` (`GaussianLean.Taper.angFT`):

* `Decay F N`: `|F(x)| ≤ C (1+|x|)^{-N}`; for `N > d`, `∑_{m∈ℤ^d} (1+|m|)^{-N} < ∞` (`summable_one_add_norm_zvec`, from
  Mathlib's `ZLattice.summable_norm_rpow`).
* **Poisson summation** (`poisson_euclid`): if `g` is continuous and `g`, `𝓕g` decay with an exponent `N > d`, then for
  every `x`, `∑_{m∈ℤ^d} g(x+m) = ∑_{n∈ℤ^d} 𝓕g(-2πn) e^{2πi⟨n,x⟩}` (both series absolutely convergent).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.Poisson
open MeasureTheory Complex Set TopologicalSpace GaussianLean.Taper
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-! ### Decay -/

/-- Polynomial decay with exponent `N`: `‖F x‖ ≤ C (1+‖x‖)^{-N}`. -/
def Decay {V : Type*} [NormedAddCommGroup V] (F : V → ℂ) (N : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ (-N)

lemma one_add_norm_pos' {V : Type*} [NormedAddCommGroup V] (x : V) : 0 < 1 + ‖x‖ := by
  linarith [norm_nonneg x]

/-- Peetre-type shift bound `(1+|x+y|)^{-N} ≤ (1+|x|)^N (1+|y|)^{-N}`. -/
lemma shift_bound {V : Type*} [NormedAddCommGroup V] (x y : V) {N : ℝ} (hN : 0 ≤ N) :
    (1 + ‖x + y‖) ^ (-N) ≤ (1 + ‖x‖) ^ N * (1 + ‖y‖) ^ (-N) := by
  have h1 : 1 + ‖y‖ ≤ (1 + ‖x + y‖) * (1 + ‖x‖) := by
    have : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by
      calc ‖y‖ = ‖(x + y) + (-x)‖ := by congr 1; abel
        _ ≤ ‖x + y‖ + ‖-x‖ := norm_add_le _ _
        _ = ‖x + y‖ + ‖x‖ := by rw [norm_neg]
    nlinarith [norm_nonneg x, norm_nonneg (x + y)]
  have hp := one_add_norm_pos' (x + y)
  have hq := one_add_norm_pos' x
  have hr := one_add_norm_pos' y
  have h2 : (1 + ‖y‖) ^ N ≤ (1 + ‖x + y‖) ^ N * (1 + ‖x‖) ^ N := by
    rw [← Real.mul_rpow hp.le hq.le]
    exact Real.rpow_le_rpow hr.le h1 hN
  rw [Real.rpow_neg hp.le, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  have hpN : 0 < (1 + ‖x + y‖) ^ N := Real.rpow_pos_of_pos hp N
  have hrN : 0 < (1 + ‖y‖) ^ N := Real.rpow_pos_of_pos hr N
  rw [inv_le_comm₀ hpN (by positivity), inv_div, div_le_iff₀ (Real.rpow_pos_of_pos hq N)]
  linarith

/-- `∑_{m∈ℤ^ι} (1+‖m‖)^{-N} < ∞` for `N > card ι` (sup norm on `ι → ℝ`). -/
theorem summable_one_add_norm_zvec {N : ℝ} (hN : (Fintype.card ι : ℝ) < N) :
    Summable fun m : ι → ℤ => (1 + ‖zvec m‖) ^ (-N) := by
  set L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have hrank : Module.finrank ℤ L = Fintype.card ι :=
    finrank_span_eq_card ((Pi.basisFun ℝ ι).linearIndependent.restrict_scalars' ℤ)
  have hs : Summable fun z : L => ‖z‖ ^ (-N) :=
    ZLattice.summable_norm_rpow L (-N) (by rw [hrank]; linarith)
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN.le
  have hs' : Summable fun z : L => (1 + ‖(z : ι → ℝ)‖) ^ (-N) := by
    have hind : Summable fun z : L => if z = 0 then (1 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) (fun z hz => by simp at hz; simp [hz])
    refine Summable.of_nonneg_of_le (fun z => (Real.rpow_pos_of_pos (one_add_norm_pos' _) _).le)
      (fun z => ?_) (hs.add hind)
    by_cases hz : z = 0
    · subst hz; simp; exact Real.rpow_nonneg le_rfl _
    · simp only [hz, ite_false, add_zero]
      have hz' : (z : ι → ℝ) ≠ 0 := fun h => hz (Subtype.ext (by simpa using h))
      have hpos : 0 < ‖(z : ι → ℝ)‖ := norm_pos_iff.2 hz'
      show (1 + ‖(z : ι → ℝ)‖) ^ (-N) ≤ ‖(z : ι → ℝ)‖ ^ (-N)
      exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  have := (latEquiv (ι := ι)).summable_iff.2 hs'
  exact this

/-! ### Euclidean space -/

/-- The integer point `m ∈ ℤ^ι` of `EuclideanSpace ℝ ι`. -/
def zE (m : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (zvec m)

lemma norm_le_norm_toLp (x : ι → ℝ) : ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ ι) i

lemma inner_toLp (x y : ι → ℝ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ ι), WithLp.toLp 2 y⟫ = pairing x y := by
  rw [PiLp.inner_apply]
  simp [pairing, mul_comm]

/-- The function `g` read on `ι → ℝ`. -/
def onPi (g : EuclideanSpace ℝ ι → ℂ) (hg : Continuous g) : C(ι → ℝ, ℂ) :=
  ⟨fun x => g (WithLp.toLp 2 x), hg.comp (PiLp.continuous_toLp 2 _)⟩

lemma decay_rpow_mono {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 ≤ N) :
    b ^ (-N) ≤ a ^ (-N) := Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

theorem locSummable_onPi {g : EuclideanSpace ℝ ι → ℂ} (hc : Continuous g) {N : ℝ}
    (hN : (Fintype.card ι : ℝ) < N) (hg : Decay g N) : LocSummable (onPi g hc) := by
  obtain ⟨C, hC0, hC⟩ := hg
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN.le
  intro K
  obtain ⟨R, hR⟩ := (K.isCompact.isBounded).exists_norm_le
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    ((summable_one_add_norm_zvec hN).mul_left (C * (1 + max R 0) ^ N))
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have hxK : ‖(x : ι → ℝ)‖ ≤ max R 0 := (hR _ x.2).trans (le_max_left _ _)
  show ‖g (WithLp.toLp 2 ((x : ι → ℝ) + zvec m))‖ ≤ _
  calc ‖g (WithLp.toLp 2 ((x : ι → ℝ) + zvec m))‖
      ≤ C * (1 + ‖(WithLp.toLp 2 ((x : ι → ℝ) + zvec m) : EuclideanSpace ℝ ι)‖) ^ (-N) := hC _
    _ ≤ C * (1 + ‖(x : ι → ℝ) + zvec m‖) ^ (-N) := by
        gcongr ?_ * ?_
        exact decay_rpow_mono (one_add_norm_pos' _) (by linarith [norm_le_norm_toLp ((x : ι → ℝ) + zvec m)]) hN0
    _ ≤ C * ((1 + ‖(x : ι → ℝ)‖) ^ N * (1 + ‖zvec m‖) ^ (-N)) := by
        gcongr; exact shift_bound _ _ hN0
    _ ≤ C * ((1 + max R 0) ^ N * (1 + ‖zvec m‖) ^ (-N)) := by
        gcongr
    _ = C * (1 + max R 0) ^ N * (1 + ‖zvec m‖) ^ (-N) := by ring

theorem piFT_onPi {g : EuclideanSpace ℝ ι → ℂ} (hc : Continuous g) (ξ : ι → ℝ) :
    piFT (onPi g hc) ξ = angFT g (-(2 * π) • WithLp.toLp 2 ξ) := by
  unfold piFT angFT
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  congr 1; ext x
  simp only [onPi, ContinuousMap.coe_mk]
  congr 2
  rw [inner_smul_right, inner_toLp, pairing_comm]
  push_cast; ring

/-- **Poisson summation on `EuclideanSpace ℝ ι`, angular convention.** If `g` is continuous and `g` and `𝓕g` decay
like `(1+|x|)^{-N}` with `N > d`, then for every `x`,
`∑_{m∈ℤ^d} g(x+m) = ∑_{n∈ℤ^d} 𝓕g(-2πn) e^{2πi⟨n,x⟩}`, the right side converging absolutely. -/
theorem hasSum_poisson_euclid {g : EuclideanSpace ℝ ι → ℂ} (hc : Continuous g) {N : ℝ}
    (hN : (Fintype.card ι : ℝ) < N) (hg : Decay g N) (hF : Decay (angFT g) N) (x : EuclideanSpace ℝ ι) :
    HasSum (fun n : ι → ℤ => angFT g (-(2 * π) • zE n) *
        Complex.exp (2 * π * (⟪zE n, x⟫ : ℝ) * I))
      (∑' m : ι → ℤ, g (x + zE m)) := by
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN.le
  have hloc := locSummable_onPi hc hN hg
  have hsum : Summable fun n : ι → ℤ => piFT (onPi g hc) (zvec n) := by
    obtain ⟨C, hC0, hC⟩ := hF
    refine Summable.of_norm_bounded ((summable_one_add_norm_zvec hN).mul_left C) fun n => ?_
    rw [piFT_onPi]
    refine (hC _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0
    refine decay_rpow_mono (one_add_norm_pos' (zvec n)) ?_ hN0
    have h1 := norm_le_norm_toLp (ι := ι) (zvec n)
    have h2 : ‖(-(2 * π) • WithLp.toLp 2 (zvec n) : EuclideanSpace ℝ ι)‖ =
        2 * π * ‖(WithLp.toLp 2 (zvec n) : EuclideanSpace ℝ ι)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    nlinarith [norm_nonneg (WithLp.toLp 2 (zvec n) : EuclideanSpace ℝ ι)]
  have := hasSum_piFT hloc hsum (WithLp.ofLp x)
  have e1 : (fun n : ι → ℤ => angFT g (-(2 * π) • zE n) * Complex.exp (2 * π * (⟪zE n, x⟫ : ℝ) * I)) =
      fun n => piFT (onPi g hc) (zvec n) * expn n (WithLp.ofLp x) := by
    funext n
    rw [piFT_onPi]
    unfold expn
    have : ⟪zE n, x⟫ = pairing (zvec n) (WithLp.ofLp x) := by
      rw [← inner_toLp]; rfl
    rw [this]; rfl
  have e2 : ∑' m : ι → ℤ, g (x + zE m) = ∑' m : ι → ℤ, onPi g hc (WithLp.ofLp x + zvec m) := by
    congr 1
  rw [e1, e2]; exact this

theorem poisson_euclid {g : EuclideanSpace ℝ ι → ℂ} (hc : Continuous g) {N : ℝ}
    (hN : (Fintype.card ι : ℝ) < N) (hg : Decay g N) (hF : Decay (angFT g) N) (x : EuclideanSpace ℝ ι) :
    ∑' m : ι → ℤ, g (x + zE m) =
      ∑' n : ι → ℤ, angFT g (-(2 * π) • zE n) * Complex.exp (2 * π * (⟪zE n, x⟫ : ℝ) * I) :=
  (hasSum_poisson_euclid hc hN hg hF x).tsum_eq.symm

end GaussianLean.Poisson
