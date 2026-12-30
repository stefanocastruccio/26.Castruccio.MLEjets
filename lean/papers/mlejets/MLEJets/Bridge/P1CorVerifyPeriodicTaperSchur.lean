import MLEJets.Bridge.P1CorVerifyPeriodicRealify
import GaussianLean.Lattice.PSeries
import GaussianLean.PeriodogramRegression.LinearStatistics
import GaussianLean.Tapers.CubeExponentials

/-!
# `cor:verify`(b), periodic designs, part 25: the Schur test over the taper frequency lattice

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.472-476): the normalised off-diagonal blocks are
bounded by `C(1+|k-l|)^{-a} + Ch^M`, `a > d`, and the frequencies `k` run over the lattice `Λ = (2π/L)ℤ^d`
(`latticePt d (2π/L)`); the Schur test bounds the off-diagonal part of the Gram quadratic form by
`(C·T_a + |K|·Ch^M)·Σ|c_k|²`, with `T_a = Σ_{m∈ℤ^d}(1+|am|)^{-a}` independent of the frequency set.

General (namespace `MLEJets.Periodic`):
* `latticePt_sub`: `a(m - m₀) = am - am₀`;
* **`summable_lattice_decay`**: `Σ_{m∈ℤ^d}(1+|am|)^{-s}` converges for `a > 0`, `s > d`;
* **`lattice_decay_rowsum_le`**: for every finite `K ⊆ ℤ^d` and every centre `m₀`,
  `Σ_{m∈K}(1+|am - am₀|)^{-s} ≤ T_s := Σ'_m (1+|am|)^{-s}` (the uniform Schur row bound);
* **`schur_lattice_decay`**: the Schur test for the kernel `W_{ml} = C(1+|am-al|)^{-s} + ε`:
  `Σ_{m,l∈K}|c_m||c_l|W_{ml} ≤ (C·T_s + |K|ε)·Σ_{m∈K}c_m²`;
* **`schur_lattice_offdiag`**: the same with any kernel `|V_{ml}| ≤ W_{ml}` and symmetric bound;
* `lat_eq_latticePt`: the library frequency lattice `Taper.lat L` (`(2π/L)ℤ^d`, used by `gram_op_asymp`) is
  `latticePt d (2π/L)`;
* **`taper_laurent_block`**: the sharp Laurent bound `L^d sup χ²/∫χ²` for the block section `T ⊗ I_p`;
* **`block_gram_le_sharp`**: Laurent section plus Schur-small error: `Σ X_{kl} ≤ (L^dB²/∫χ² + η)Σ|z_k|²`;
* **`schur_lattice_two`**: the form of `taperBlock_fam`: if `|V_{ml}| ≤ C(1+|am-al|)^{-s}α_mα_l + εβ_mβ_l`
  (`α_m = √Q_m`, `β_m` the ℓ¹ norm of the error), then `|Σ_{m,l∈K}V_{ml}| ≤ C·T_s·Σα_m² + ε|K|Σβ_m²`. After the
  normalisation `y = D(k)G'_h(k)^{-1/2}e_j` (so `Q_k = 1`) this is the Schur bound on the normalised Gram matrix.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Finset Real GaussianLean

variable {d : ℕ}

/-- Lattice points subtract coordinatewise. -/
lemma latticePt_sub (a : ℝ) (m m₀ : Fin d → ℤ) :
    latticePt d a (m - m₀) = latticePt d a m - latticePt d a m₀ := by
  ext i; simp [latticePt_apply]; ring

lemma latticePt_norm_pos {a : ℝ} (ha : 0 < a) {m : Fin d → ℤ} (hm : m ≠ 0) :
    0 < ‖latticePt d a m‖ := by
  refine norm_pos_iff.2 fun h0 => hm ?_
  funext i
  have h1 : latticePt d a m i = 0 := by rw [h0]; rfl
  rw [latticePt_apply] at h1
  have : (m i : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_left ha.ne'
  exact_mod_cast this

/-- **Lattice decay sums converge**: `Σ_{m∈ℤ^d}(1+|am|)^{-s} < ∞` for `a > 0`, `s > d`. -/
theorem summable_lattice_decay {a s : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) :
    Summable fun m : Fin d → ℤ => (1 + ‖latticePt d a m‖) ^ (-s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have h1 : Summable fun m : Fin d → ℤ => ‖latticePt d a m‖ ^ (-s) :=
    summable_lattice_rpow_all ha (by linarith)
  have h2 : Summable fun m : Fin d → ℤ => if m = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h1.add h2)
  by_cases hm : m = 0
  · subst hm
    have h0 : latticePt d a 0 = 0 := by ext i; simp [latticePt_apply]
    simp only [h0, norm_zero, add_zero, ite_true, Real.one_rpow]
    rw [Real.zero_rpow (by linarith)]; norm_num
  · simp only [hm, ite_false, add_zero]
    have hp := latticePt_norm_pos ha hm
    exact Real.rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)

/-- **Uniform Schur row bound over the frequency lattice**: for every finite `K ⊆ ℤ^d` and centre `m₀`,
`Σ_{m∈K}(1+|am - am₀|)^{-s} ≤ Σ'_{m∈ℤ^d}(1+|am|)^{-s}`. -/
theorem lattice_decay_rowsum_le {a s : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (K : Finset (Fin d → ℤ))
    (m₀ : Fin d → ℤ) :
    ∑ m ∈ K, (1 + ‖latticePt d a m - latticePt d a m₀‖) ^ (-s) ≤
      ∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s) := by
  set f : (Fin d → ℤ) → ℝ := fun m => (1 + ‖latticePt d a m‖) ^ (-s)
  have hinj : Set.InjOn (fun m : Fin d → ℤ => m - m₀) K := fun x _ y _ h => sub_left_injective h
  calc ∑ m ∈ K, (1 + ‖latticePt d a m - latticePt d a m₀‖) ^ (-s)
      = ∑ m ∈ K, f (m - m₀) := by
        refine sum_congr rfl fun m _ => ?_
        simp only [f, latticePt_sub]
    _ = ∑ m ∈ K.image (fun m => m - m₀), f m := (sum_image hinj).symm
    _ ≤ ∑' m, f m := (summable_lattice_decay ha hs).sum_le_tsum _ (fun m _ => by positivity)

/-- The lattice decay constant `T_s` is nonnegative. -/
lemma lattice_decay_tsum_nonneg (a s : ℝ) :
    0 ≤ ∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s) :=
  tsum_nonneg fun m => by positivity

/-- **Schur test over the frequency lattice**: for the kernel `W_{ml} = C(1+|am-al|)^{-s} + ε` (`C, ε ≥ 0`,
`a > 0`, `s > d`) and any coefficients `c`,
`Σ_{m,l∈K}|c_m||c_l|W_{ml} ≤ (C·T_s + |K|ε)·Σ_{m∈K}c_m²`. -/
theorem schur_lattice_decay {a s C ε : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (K : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) :
    ∑ m ∈ K, ∑ l ∈ K, |c m| * |c l| *
        (C * (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s) + ε) ≤
      (C * ∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s) + K.card * ε) * ∑ m ∈ K, c m ^ 2 := by
  refine sum_mul_mul_le_schur K c _ (fun m l => by positivity) (fun m l => ?_) (fun m _ => ?_)
  · rw [← norm_neg (latticePt d a m - latticePt d a l), neg_sub]
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have := lattice_decay_rowsum_le ha hs K m
    have h' : ∑ l ∈ K, (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s) =
        ∑ l ∈ K, (1 + ‖latticePt d a l - latticePt d a m‖) ^ (-s) :=
      sum_congr rfl fun l _ => by rw [← norm_neg (latticePt d a m - latticePt d a l), neg_sub]
    rw [h']
    gcongr

/-- **Schur test for a kernel dominated by lattice decay**: if `|V_{ml}| ≤ C(1+|am-al|)^{-s} + ε` on `K`, then
`|Σ_{m,l∈K}c_m c_l V_{ml}| ≤ (C·T_s + |K|ε)·Σ_{m∈K}c_m²`. This is the step that turns the normalised block bound
(`taperBlock_fam` after dividing by `√(Q_kQ_l)`) into a bound on the off-diagonal part of the taper Gram form. -/
theorem schur_lattice_offdiag {a s C ε : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (K : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) (V : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (hV : ∀ m ∈ K, ∀ l ∈ K, |V m l| ≤ C * (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s) + ε) :
    |∑ m ∈ K, ∑ l ∈ K, c m * c l * V m l| ≤
      (C * ∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s) + K.card * ε) * ∑ m ∈ K, c m ^ 2 := by
  refine le_trans ?_ (schur_lattice_decay ha hs hC hε K c)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hV m hm l hl) (by positivity)

/-- The library frequency lattice `Taper.lat L = (2π/L)ℤ^d` is `latticePt d (2π/L)`. -/
lemma lat_eq_latticePt (L : ℝ) (n : Fin d → ℤ) :
    GaussianLean.Taper.lat L n = latticePt d (2 * π / L) n := rfl

/-- **Two-weight Schur test over the frequency lattice**, in the form produced by `taperBlock_fam`: if
`|V_{ml}| ≤ C(1+|am-al|)^{-s}α_mα_l + εβ_mβ_l` on `K` (`C, ε ≥ 0`, `a > 0`, `s > d`), then
`|Σ_{m,l∈K}V_{ml}| ≤ C·T_s·Σ_{m∈K}α_m² + ε|K|Σ_{m∈K}β_m²`. -/
theorem schur_lattice_two {a s C ε : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (K : Finset (Fin d → ℤ)) (α β : (Fin d → ℤ) → ℝ) (V : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (hV : ∀ m ∈ K, ∀ l ∈ K, |V m l| ≤
      C * (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s) * |α m| * |α l| + ε * |β m| * |β l|) :
    |∑ m ∈ K, ∑ l ∈ K, V m l| ≤
      C * (∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s)) * ∑ m ∈ K, α m ^ 2 +
        ε * K.card * ∑ m ∈ K, β m ^ 2 := by
  have h1 := schur_lattice_decay (C := C) (ε := 0) ha hs hC le_rfl K α
  simp only [add_zero, mul_zero] at h1
  have h2 : ∑ m ∈ K, ∑ l ∈ K, ε * |β m| * |β l| = ε * (∑ m ∈ K, |β m|) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have h3 : (∑ m ∈ K, |β m|) ^ 2 ≤ K.card * ∑ m ∈ K, |β m| ^ 2 := sq_sum_le_card_mul_sum_sq
  simp only [sq_abs] at h3
  calc |∑ m ∈ K, ∑ l ∈ K, V m l|
      ≤ ∑ m ∈ K, ∑ l ∈ K, |V m l| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ m ∈ K, ∑ l ∈ K, (|α m| * |α l| * (C * (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s)) +
          ε * |β m| * |β l|) :=
        sum_le_sum fun m hm => sum_le_sum fun l hl => (hV m hm l hl).trans_eq (by ring)
    _ = ∑ m ∈ K, ∑ l ∈ K, |α m| * |α l| * (C * (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s)) +
          ε * (∑ m ∈ K, |β m|) ^ 2 := by
        rw [← h2, ← sum_add_distrib]
        exact sum_congr rfl fun m _ => sum_add_distrib
    _ ≤ C * (∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s)) * ∑ m ∈ K, α m ^ 2 +
          ε * (K.card * ∑ m ∈ K, β m ^ 2) := by
        gcongr
    _ = _ := by ring

/-- **`gd-lem:taperc`(3), Laurent part, block form**: the section `T_{kl} = ĉ(l-k)/ĉ(0)` tensored with the identity
of `ℂ^p` (the limit of the normalised blocks, l.474) satisfies
`0 ≤ Re Σ_{k,l∈S}(z_k^*z_l)T_{kl} ≤ (L^d B²/∫χ²)·Σ_{k∈S}Σ_j|z_{k,j}|²`, coordinatewise from
`taper_laurent_normalized`. This is the sharp constant `L^d sup χ²/∫χ²` of the paper. -/
theorem taper_laurent_block {p : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hsupp : Function.support χ ⊆ GaussianLean.Taper.cube a L) (hpos : 0 < ∫ x, χ x ^ 2)
    (S : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → Fin p → ℂ) :
    0 ≤ (∑ k ∈ S, ∑ l ∈ S, (star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re ∧
    (∑ k ∈ S, ∑ l ∈ S, (star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re ≤
      L ^ d * B ^ 2 / (∫ x, χ x ^ 2) * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 := by
  have e : (∑ k ∈ S, ∑ l ∈ S, (star (z k) ⬝ᵥ z l) *
      (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
        GaussianLean.Taper.chat χ 0)) =
      ∑ j, ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (z k j) * z l j *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul, Complex.star_def]
  rw [e, Complex.re_sum]
  have hj := fun j : Fin p =>
    GaussianLean.Taper.taper_laurent_normalized a hL hc hB hsupp hpos S (fun k => z k j)
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    obtain ⟨r, hr, hr0, -⟩ := hj j
    rw [hr, Complex.ofReal_re]; exact hr0
  · rw [Finset.sum_comm (s := S), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨r, hr, -, hrle⟩ := hj j
    rw [hr, Complex.ofReal_re]; exact hrle

/-- **`gd-lem:taperc`(3), block form with the sharp constant**: if a real block form `X_{kl}` is within
`φ_{kl}|z_k||z_l|` of the Laurent block form `Re(z_k^*z_l)T_{kl}` (`φ ≥ 0` symmetric with row sums `≤ η` on `S`,
e.g. from `taperBlock_fam_whiten` off a band and the convergence of the blocks to `T_{kl}I` on it), then
`Σ_{k,l∈S}X_{kl} ≤ (L^dB²/∫χ² + η)Σ_k|z_k|²`. -/
theorem block_gram_le_sharp {p : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hsupp : Function.support χ ⊆ GaussianLean.Taper.cube a L) (hpos : 0 < ∫ x, χ x ^ 2)
    (S : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → Fin p → ℂ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) {η : ℝ} (hφ0 : ∀ k l, 0 ≤ φ k l) (hφs : ∀ k l, φ k l = φ l k)
    (hrow : ∀ k ∈ S, ∑ l ∈ S, φ k l ≤ η)
    (hX : ∀ k ∈ S, ∀ l ∈ S, |X k l - ((star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re| ≤
        φ k l * √(∑ j, ‖z k j‖ ^ 2) * √(∑ j, ‖z l j‖ ^ 2)) :
    ∑ k ∈ S, ∑ l ∈ S, X k l ≤ (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 := by
  set α : (Fin d → ℤ) → ℝ := fun k => √(∑ j, ‖z k j‖ ^ 2)
  have hα2 : ∀ k, α k ^ 2 = ∑ j, ‖z k j‖ ^ 2 := fun k =>
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hL2 := (taper_laurent_block a hL hc hB hsupp hpos S z).2
  rw [Complex.re_sum] at hL2
  simp only [Complex.re_sum] at hL2
  have hE : ∑ k ∈ S, ∑ l ∈ S, |α k| * |α l| * φ k l ≤ η * ∑ k ∈ S, α k ^ 2 :=
    GaussianLean.sum_mul_mul_le_schur S α φ hφ0 hφs hrow
  simp only [hα2, abs_of_nonneg (Real.sqrt_nonneg _), α] at hE
  have hsplit : ∑ k ∈ S, ∑ l ∈ S, X k l ≤
      ∑ k ∈ S, ∑ l ∈ S, ((star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re +
      ∑ k ∈ S, ∑ l ∈ S, √(∑ j, ‖z k j‖ ^ 2) * √(∑ j, ‖z l j‖ ^ 2) * φ k l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have := hX k hk l hl
    have h2 := le_abs_self (X k l - ((star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re)
    nlinarith
  calc ∑ k ∈ S, ∑ l ∈ S, X k l ≤ _ := hsplit
    _ ≤ L ^ d * B ^ 2 / (∫ x, χ x ^ 2) * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 + η * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 :=
        add_le_add hL2 hE
    _ = _ := by ring

end MLEJets.Periodic
