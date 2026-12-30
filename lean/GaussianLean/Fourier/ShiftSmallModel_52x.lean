import Mathlib
import GaussianLean.Fourier.LocStatZero_52x
import GaussianLean.Fourier.ContPathRegressors_52s
import GaussianLean.Fourier.RegressorExpansion_52s

/-!
# Small relative shifts of the spectral density from the value form of Assumptions A–C

The hypothesis `ShiftSmall_52x f q` of the derivative-free `lem:locstat` (`LocStatZero_52x.lean`) follows from the
value (`|a| = 0`) clauses of Assumptions A–C, i.e. from `ContBasisDecay_52s` and `ContBasisValue_52s`:
`f = ∑_j μ_j ∑_i T_{ji} e_i(ω̂)|ω|^{-2β-γ_i} + O(|ω|^{-2β-γ_R})` with continuous `e_i` on the sphere.

* `RelContS_52x g s`: `|g(k+η) - g(k)| = o((1+|k|)^{-s})` uniformly on `|η| ≤ ε|k|`; closed under sums, scalar
  multiples and perturbations by `O((1+|ω|)^{-s-γ})`, `γ > 0`; homogeneous terms have it (`relCont_homog_52s`).
* `relContS_of_model_52x`: the density of the model has it with `s = 2β`.
* `shiftSmall_of_relContS_52x`: with the two-sided bound of Assumption A, `RelContS f s` gives
  `ShiftSmall_52x f (s+1)` (Peetre for the far shifts).
* **`locStatUnif_of_model_52x`**: Lemma `lem:locstat` (uniform form) under the value form of Assumptions A–C;
  no derivative of `f` is used.

No `sorry`, no new axiom.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Real Filter Metric MeasureTheory
open scoped Topology

namespace GaussianLean.ContPathR52x

open GaussianLean.ContPathR52s

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Relative continuity at scale `ε|k|`**: `|g(k+η) - g(k)| = o((1+|k|)^{-s})` uniformly on `|η| ≤ ε|k|`. -/
def RelContS_52x (g : V → ℝ) (s : ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0, ∃ R : ℝ, ∀ k η : V, R ≤ ‖k‖ → ‖η‖ ≤ ε * ‖k‖ → |g (k + η) - g k| ≤ δ * (1 + ‖k‖) ^ (-s)

namespace RelContS_52x

variable {g h : V → ℝ} {s : ℝ}

lemma zero : RelContS_52x (fun _ : V => (0 : ℝ)) s := fun δ hδ =>
  ⟨1, one_pos, 0, fun k η _ _ => by simp only [sub_self, abs_zero]; positivity⟩

lemma add (hg : RelContS_52x g s) (hh : RelContS_52x h s) : RelContS_52x (fun ω => g ω + h ω) s := by
  intro δ hδ
  obtain ⟨ε1, hε1, R1, H1⟩ := hg (δ / 2) (by positivity)
  obtain ⟨ε2, hε2, R2, H2⟩ := hh (δ / 2) (by positivity)
  refine ⟨min ε1 ε2, lt_min hε1 hε2, max R1 R2, fun k η hk hη => ?_⟩
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
  have a1 := H1 k η ((le_max_left _ _).trans hk) (hη.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0))
  have a2 := H2 k η ((le_max_right _ _).trans hk) (hη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hk0))
  calc |g (k + η) + h (k + η) - (g k + h k)| = |(g (k + η) - g k) + (h (k + η) - h k)| := by ring_nf
    _ ≤ |g (k + η) - g k| + |h (k + η) - h k| := abs_add_le _ _
    _ ≤ δ / 2 * (1 + ‖k‖) ^ (-s) + δ / 2 * (1 + ‖k‖) ^ (-s) := add_le_add a1 a2
    _ = _ := by ring

lemma const_mul (hg : RelContS_52x g s) (a : ℝ) : RelContS_52x (fun ω => a * g ω) s := by
  intro δ hδ
  obtain ⟨ε, hε, R, H⟩ := hg (δ / (|a| + 1)) (by positivity)
  refine ⟨ε, hε, R, fun k η hk hη => ?_⟩
  have h1 := H k η hk hη
  rw [← mul_sub, abs_mul]
  calc |a| * |g (k + η) - g k| ≤ |a| * (δ / (|a| + 1) * (1 + ‖k‖) ^ (-s)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    _ ≤ (|a| + 1) * (δ / (|a| + 1) * (1 + ‖k‖) ^ (-s)) := by gcongr; linarith
    _ = _ := by field_simp

lemma finset_sum {ι : Type*} (S : Finset ι) {G : ι → V → ℝ} (hG : ∀ i ∈ S, RelContS_52x (G i) s) :
    RelContS_52x (fun ω => ∑ i ∈ S, G i ω) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (s := s) : RelContS_52x (fun _ : V => (0 : ℝ)) s)
  | insert i S hi ih =>
    have h1 := hG i (Finset.mem_insert_self i S)
    have h2 := ih fun j hj => hG j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

lemma mono {q : ℝ} (hg : RelContS_52x g q) (hsq : s ≤ q) : RelContS_52x g s := by
  intro δ hδ
  obtain ⟨ε, hε, R, H⟩ := hg δ hδ
  refine ⟨ε, hε, R, fun k η hk hη => (H k η hk hη).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg k]) (by linarith))
    hδ.le

/-- Perturbation by `O((1+|ω|)^{-s-γ})` on `|ω| ≥ 1`, `γ > 0`. -/
lemma of_close {γ C : ℝ} (hg : RelContS_52x g s) (hγ : 0 < γ) (hsγ : 0 ≤ s + γ)
    (hclose : ∀ ω : V, 1 ≤ ‖ω‖ → |h ω - g ω| ≤ C * (1 + ‖ω‖) ^ (-(s + γ))) : RelContS_52x h s := by
  intro δ hδ
  obtain ⟨ε, hε, R, H⟩ := hg (δ / 2) (by positivity)
  set C' := (max C 0) * (2 ^ (s + γ) + 1)
  have hC' : 0 ≤ C' := by positivity
  -- `C'(1+x)^{-γ} ≤ δ/2` for large `x`
  have hlim : Tendsto (fun x : ℝ => C' * (1 + x) ^ (-γ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + x) ^ (-γ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hγ).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    simpa using h1.const_mul C'
  obtain ⟨R1, hR1⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ / 2)))
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), max (max R 2) R1, fun k η hk hη => ?_⟩
  have hkR : R ≤ ‖k‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : 2 ≤ ‖k‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkR1 : R1 ≤ ‖k‖ := (le_max_right _ _).trans hk
  have hk0 : 0 ≤ ‖k‖ := norm_nonneg k
  have hηε : ‖η‖ ≤ ε * ‖k‖ := hη.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0)
  have hη2 : ‖η‖ ≤ ‖k‖ / 2 := by
    have := hη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hk0); linarith
  have hkη : ‖k‖ / 2 ≤ ‖k + η‖ := by
    have := norm_sub_norm_le k (-η); rw [sub_neg_eq_add, norm_neg] at this; linarith
  have hkη1 : 1 ≤ ‖k + η‖ := by linarith
  have hb : (1 + ‖k + η‖) ^ (-(s + γ)) ≤ 2 ^ (s + γ) * (1 + ‖k‖) ^ (-(s + γ)) := by
    have h1 : (1 + ‖k‖) / 2 ≤ 1 + ‖k + η‖ := by linarith
    calc (1 + ‖k + η‖) ^ (-(s + γ)) ≤ ((1 + ‖k‖) / 2) ^ (-(s + γ)) :=
          rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = 2 ^ (s + γ) * (1 + ‖k‖) ^ (-(s + γ)) := by
          rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, inv_inv, mul_comm]
  have e1 := hclose (k + η) hkη1
  have e2 := hclose k (by linarith)
  have hsplit : (1 + ‖k‖) ^ (-(s + γ)) = (1 + ‖k‖) ^ (-s) * (1 + ‖k‖) ^ (-γ) := by
    rw [← rpow_add (by positivity)]; ring_nf
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hpk : 0 ≤ (1 + ‖k‖) ^ (-(s + γ)) := by positivity
  have hpkη : 0 ≤ (1 + ‖k + η‖) ^ (-(s + γ)) := by positivity
  have hE : |h (k + η) - g (k + η)| + |h k - g k| ≤ δ / 2 * (1 + ‖k‖) ^ (-s) := by
    calc |h (k + η) - g (k + η)| + |h k - g k|
        ≤ max C 0 * (2 ^ (s + γ) * (1 + ‖k‖) ^ (-(s + γ))) + max C 0 * (1 + ‖k‖) ^ (-(s + γ)) := by
          refine add_le_add (e1.trans ?_) (e2.trans (mul_le_mul_of_nonneg_right hCm hpk))
          exact (mul_le_mul_of_nonneg_right hCm hpkη).trans (mul_le_mul_of_nonneg_left hb (le_max_right _ _))
      _ = (C' * (1 + ‖k‖) ^ (-γ)) * (1 + ‖k‖) ^ (-s) := by rw [hsplit]; simp only [C']; ring
      _ ≤ δ / 2 * (1 + ‖k‖) ^ (-s) := mul_le_mul_of_nonneg_right (hR1 _ hkR1) (by positivity)
  have hm := H k η hkR hηε
  calc |h (k + η) - h k| = |(g (k + η) - g k) + (h (k + η) - g (k + η)) - (h k - g k)| := by ring_nf
    _ ≤ |g (k + η) - g k| + |h (k + η) - g (k + η)| + |h k - g k| := by
        have := abs_add_le (g (k + η) - g k) (h (k + η) - g (k + η))
        have := abs_sub (g (k + η) - g k + (h (k + η) - g (k + η))) (h k - g k)
        linarith
    _ ≤ δ / 2 * (1 + ‖k‖) ^ (-s) + δ / 2 * (1 + ‖k‖) ^ (-s) := by linarith
    _ = _ := by ring

end RelContS_52x

/-- Homogeneous terms: `homogCut e q` is relatively continuous at order `q` (`relCont_homog_52s`). -/
lemma relContS_homogCut_52x {e : V → ℝ} (he : ContinuousOn e (sphere (0 : V) 1)) {q : ℝ} (hq : 0 ≤ q) :
    RelContS_52x (homogCut_52s e q) q :=
  relCont_homog_52s he hq

/-- **Relative continuity plus Assumption A give small relative shifts**: `ShiftSmall_52x f (s+1)`. -/
theorem shiftSmall_of_relContS_52x {f : V → ℝ} {c C s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hR : RelContS_52x f s) : ShiftSmall_52x f (s + 1) := by
  intro δ hδ
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hlow ω)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  obtain ⟨ε, hε, R, H⟩ := hR (δ * c) (by positivity)
  set B := C / c + 1
  have hB : 0 < B := by positivity
  refine ⟨max R (B / (δ * ε)), fun k hk η => ?_⟩
  have hkR : R ≤ ‖k‖ := (le_max_left _ _).trans hk
  have hkB : B / (δ * ε) ≤ ‖k‖ := (le_max_right _ _).trans hk
  have hη1 : 1 ≤ (1 + ‖η‖) ^ (s + 1) := one_le_rpow (by linarith [norm_nonneg η]) (by linarith)
  by_cases hη : ‖η‖ ≤ ε * ‖k‖
  · have h1 := H k η hkR hη
    have h2 : δ * c * (1 + ‖k‖) ^ (-s) ≤ δ * f k := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlow k) hδ.le
    have h3 : δ * f k ≤ δ * (1 + ‖η‖) ^ (s + 1) * f k := by
      have := mul_le_mul_of_nonneg_right hη1 (mul_nonneg hδ.le (hf0 k))
      nlinarith
    linarith
  · push Not at hη
    have hP := peetre_upper_abs hc hlow hup (k + η) k
    rw [add_sub_cancel_left, abs_of_nonneg hs] at hP
    have hη0 : 0 < 1 + ‖η‖ := by positivity
    have hsplit : (1 + ‖η‖) ^ (s + 1) = (1 + ‖η‖) ^ s * (1 + ‖η‖) := by
      rw [rpow_add hη0, rpow_one]
    have hps : 1 ≤ (1 + ‖η‖) ^ s := one_le_rpow (by linarith [norm_nonneg η]) hs
    have hfk := hf0 k
    have hfkη := hf0 (k + η)
    have habs : |f (k + η) - f k| ≤ B * (1 + ‖η‖) ^ s * f k := by
      rw [abs_le]; constructor
      · have : f k ≤ (1 + ‖η‖) ^ s * f k := by nlinarith
        simp only [B]; nlinarith [div_pos hC hc, mul_nonneg (div_pos hC hc).le (mul_nonneg (by linarith : (0:ℝ) ≤ (1 + ‖η‖) ^ s) hfk)]
      · simp only [B]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (1 + ‖η‖) ^ s) hfk]
    -- `B ≤ δ(1+|η|)`
    have hBη : B ≤ δ * (1 + ‖η‖) := by
      have h1 : B ≤ δ * ε * ‖k‖ := by
        rw [div_le_iff₀ (by positivity)] at hkB; linarith
      nlinarith
    refine habs.trans ?_
    rw [hsplit]
    have hq0 : 0 ≤ (1 + ‖η‖) ^ s * f k := by positivity
    calc B * (1 + ‖η‖) ^ s * f k = B * ((1 + ‖η‖) ^ s * f k) := by ring
      _ ≤ (δ * (1 + ‖η‖)) * ((1 + ‖η‖) ^ s * f k) := mul_le_mul_of_nonneg_right hBη hq0
      _ = _ := by ring

section Model

variable {J : ℕ} {f : V → ℝ} {b e : Fin (J + 1) → V → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `|ω|^{-x} ≤ 2^x (1+|ω|)^{-x}` for `|ω| ≥ 1`, `x ≥ 0`. -/
lemma norm_rpow_neg_le_52x {x : ℝ} (hx : 0 ≤ x) {ω : V} (h : 1 ≤ ‖ω‖) :
    ‖ω‖ ^ (-x) ≤ 2 ^ x * (1 + ‖ω‖) ^ (-x) := by
  have h0 : 0 < ‖ω‖ := by linarith
  have h1 : ((1 + ‖ω‖) / 2) ^ (-x) ≥ ‖ω‖ ^ (-x) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv,
    mul_comm] at h1
  exact h1

/-- **The density of the model is relatively continuous at order `2β`** (value form of Assumptions A–C). -/
theorem relContS_of_model_52x (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR) :
    RelContS_52x f (2 * β) := by
  obtain ⟨T, CT, hT1, hT0, hexp⟩ := HV.expansion
  obtain ⟨Cr, hCr⟩ := HD.rem_decay
  have hβ := HV.beta_nonneg
  have hγ := HV.gamma_nonneg
  have hγR := HD.gammaR_pos
  set Hf : V → ℝ := fun ω => ∑ j, μ j * ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω
  have hH : RelContS_52x Hf (2 * β) := by
    refine RelContS_52x.finset_sum _ fun j _ => ?_
    refine RelContS_52x.const_mul ?_ (μ j)
    refine RelContS_52x.finset_sum _ fun i _ => ?_
    refine RelContS_52x.const_mul ?_ (T j i)
    exact (relContS_homogCut_52x (HV.e_cont i) (by linarith [hγ i])).mono (by linarith [hγ i])
  refine hH.of_close (γ := γR) (C := Cr + (∑ j, |μ j|) * CT * 2 ^ (2 * β + γR)) hγR (by linarith)
    fun ω hω => ?_
  have hx : 0 ≤ 2 * β + γR := by linarith
  have hb : ‖ω‖ ^ (-(2 * β + γR)) ≤ 2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)) :=
    norm_rpow_neg_le_52x hx hω
  have hCT : 0 ≤ CT := by
    have := (abs_nonneg _).trans (hexp 0 ω hω)
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by linarith) _)
  have e1 : f ω - Hf ω = (f ω - ∑ j, μ j * b j ω) + ∑ j, μ j * (b j ω - ∑ i, T j i *
      homogCut_52s (e i) (2 * β + γ i) ω) := by
    simp only [Hf, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e1]
  have h2 : |∑ j, μ j * (b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω)| ≤
      (∑ j, |μ j|) * CT * 2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    have := hexp j ω hω
    calc |μ j| * |b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω|
        ≤ |μ j| * (CT * (2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)))) :=
          mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left hb hCT)) (abs_nonneg _)
      _ = _ := by ring
  calc _ ≤ |f ω - ∑ j, μ j * b j ω| + |∑ j, μ j * (b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω)| :=
        abs_add_le _ _
    _ ≤ Cr * (1 + ‖ω‖) ^ (-(2 * β + γR)) +
          (∑ j, |μ j|) * CT * 2 ^ (2 * β + γR) * (1 + ‖ω‖) ^ (-(2 * β + γR)) := add_le_add (hCr ω) h2
    _ = _ := by ring

/-- **Lemma `lem:locstat` (uniform form) under the value form of Assumptions A–C**, for every taper: no
derivative of `f` (and no (B2) gradient bound) is needed. -/
theorem locStatUnif_of_model_52x (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) :
    ∀ η > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ k m : V, ρ ≤ ‖k‖ → ‖m‖ ≤ r → |corrSq f A k m - rhoSq A m| ≤ η := by
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  have hs : 0 ≤ 2 * β := by linarith [HD.beta_nonneg]
  have hS := shiftSmall_of_relContS_52x hcf hs (fun ω => (hfb ω).1) (fun ω => (hfb ω).2)
    (relContS_of_model_52x HD HV)
  exact locstat_unif_of_shiftSmall_52x hcf (fun ω => (hfb ω).1) HD.f_meas (by linarith) hS hA hAc hA0

end Model

end GaussianLean.ContPathR52x
