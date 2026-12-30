import MLEJets.Bridge.P1CorVerifyPeriodicTaperNorm
import GaussianLean.Tapers.SpectralGram

/-!
# `cor:verify`(b), periodic designs, part 28: near band / far band split of the Schur row sums

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.472-476). The normalised blocks converge to
`ĉ(l-k)/ĉ(0)·I` on a band `|k-l| ≤ R` (error `δ`) and are `≤ C(1+|k-l|)^{-s}` off it. The input `φ` of
`block_gram_le_sharp` is then the band kernel `φ_{ml} = δ` (near) / `C(1+|am-al|)^{-s}` (far), whose row sums are
`≤ δ(1+R)^s T_s + C·tail_s(R)`, uniformly in the finite frequency set; the tail tends to `0` as `R → ∞`, so for every
`η > 0` there are `R, δ` with row sums `≤ η` (`exists_band_rowsum_le`).

General (namespace `MLEJets.Periodic`):
* `latticeTail a s R = Σ'_{|am| > R}(1+|am|)^{-s}`; **`tendsto_latticeTail`**: `→ 0` as `R → ∞`;
* **`lattice_far_rowsum_le`**: `Σ_{m∈K, |am-am₀|>R}(1+|am-am₀|)^{-s} ≤ latticeTail a s R`;
* **`lattice_near_card_le`**: `#{m∈K : |am-am₀| ≤ R} ≤ (1+R)^s T_s`;
* `bandKernel`, `bandKernel_nonneg`, `bandKernel_symm`, **`bandKernel_rowsum_le`**, **`exists_band_rowsum_le`**;
* **`whiten_normSq_le`**: if `S^*AS = 1` and `A ≥ c·I` (`c > 0`) then `c|Sz|² ≤ |z|²` (the bound
  `‖G'_h(k)^{-1/2}‖² ≤ 1/λ_min`, needed for the `‖y‖₁` error term);
* **`unitary_normSq`**, **`l1_sq_le`**: `|Dy| = |y|` for `D^*D = 1` and `‖y‖₁² ≤ p|y|²`;
* **`whiten_l1_sq_le`**: `c‖D S z‖₁² ≤ p|z|²`;
* `norm_star_dot_le` (Cauchy-Schwarz in `ℂ^p`), **`far_sub_laurent_le`** (far band against the Laurent section);
* **`block_gram_le_band`**, **`exists_band_block_gram_le`**: `block_gram_le_sharp` with the band kernel; for every
  `η > 0` there are `R, δ` with `Σ X ≤ (L^dB²/∫χ² + η)Σ|z_k|²`;
* **`chat_ratio_decay`**: `|ĉ(λ_l-λ_k)/ĉ(0)| ≤ C(1+|λ_k-λ_l|)^{-s}` for a taper (from `TaperGrid.chat_decay`);
* **`exists_band_block_gram_le_taper`**: the same with the far-band hypothesis on `|X_{kl}|` alone (the form of
  `taperBlock_fam_whiten`);
* `posSemidef_eq_conjTranspose_mul`, **`norm_psd_form_le`** (Cauchy-Schwarz for a PSD form),
  **`norm_sandwich_form_le`**, `posSemidef_of_re_quad`, **`norm_sandwich_quad_le`**: if `(1-ε)A ≤ B ≤ (1+ε)A` then
  `|u^*(B-A)v| ≤ ε√(u^*Au)√(v^*Av)`.

Pattern-level (`MLEJets.Periodic.PerPattern`):
* **`norm_Gp_sub_le`**, **`norm_Gp_sub_whiten_le`**: `(1-ε)f(κ_q) ≤ f(ω_q) ≤ (1+ε)f(κ_q)` on the aliases gives
  `|u^*(G'_h(ω)-G'_h(κ))v| ≤ ε√(u^*G'_h(κ)u)√(v^*G'_h(κ)v)`, and `≤ ε|z||z'|` for `u = Sz, v = Sz'`, `S^*G'_h(κ)S = 1`;
* **`bil_G`**, **`bil_Gp`**: `y^*G'_h(ω)y' = Σ_q f(ω_q)\bar u_q(y)u_q(y')` with `u_q` independent of `ω`.

General, scalar (namespace `MLEJets.Periodic`, after the pattern section):
* **`gram_op_asymp_shift`**: the library `gram_op_asymp` (`gd-lem:taperc`(3)) on a shifted lattice `λ_n + v`, with
  `ρ` uniform in the shift `v` (upper bound on the real part); proved from `exists_band_block_gram_le_taper`,
  `qinner_asymp`, `qinner_normalized_le`. This is the per-alias form of the block problem;
* **`qinner_form_le_shift`**: its unnormalised form
  `Re Σ\bar c_kc_l⟨q_{λ_l+v},q_{λ_k+v}⟩_f ≤ (L^dB²/∫χ² + η)Σ|c_k|²‖q_{λ_k+v}‖²_f`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Finset Real GaussianLean Filter Topology

variable {d : ℕ}

/-- The far tail `Σ'_{|am| > R}(1+|am|)^{-s}` of the lattice decay sum. -/
def latticeTail (a s R : ℝ) : ℝ :=
  ∑' m : Fin d → ℤ, if R < ‖latticePt d a m‖ then (1 + ‖latticePt d a m‖) ^ (-s) else 0

lemma latticeTail_nonneg (a s R : ℝ) : 0 ≤ latticeTail (d := d) a s R :=
  tsum_nonneg fun m => by split_ifs <;> positivity

/-- **The lattice tail tends to zero** (`a > 0`, `s > d`), by dominated convergence. -/
theorem tendsto_latticeTail {a s : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) :
    Tendsto (fun R => latticeTail (d := d) a s R) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∑' _m : Fin d → ℤ, (0 : ℝ) := tsum_zero.symm
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m => (1 + ‖latticePt d a m‖) ^ (-s))
    (summable_lattice_decay ha hs) (fun m => ?_) (Eventually.of_forall fun R m => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖latticePt d a m‖] with R hR
    simp [not_lt.2 hR]
  · split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp only [norm_zero]; positivity

/-- **Far-band row sums**: `Σ_{m∈K, |am-am₀|>R}(1+|am-am₀|)^{-s} ≤ latticeTail a s R`, uniformly in `K`, `m₀`. -/
theorem lattice_far_rowsum_le {a s : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (R : ℝ) (K : Finset (Fin d → ℤ))
    (m₀ : Fin d → ℤ) :
    ∑ m ∈ K, (if R < ‖latticePt d a m - latticePt d a m₀‖ then
        (1 + ‖latticePt d a m - latticePt d a m₀‖) ^ (-s) else 0) ≤ latticeTail (d := d) a s R := by
  set f : (Fin d → ℤ) → ℝ := fun m =>
    if R < ‖latticePt d a m‖ then (1 + ‖latticePt d a m‖) ^ (-s) else 0
  have hf0 : ∀ m, 0 ≤ f m := fun m => by simp only [f]; split_ifs <;> positivity
  have hfs : Summable f := (summable_lattice_decay ha hs).of_nonneg_of_le hf0 fun m => by
    simp only [f]; split_ifs
    · exact le_rfl
    · positivity
  have hinj : Set.InjOn (fun m : Fin d → ℤ => m - m₀) K := fun x _ y _ h => sub_left_injective h
  calc ∑ m ∈ K, (if R < ‖latticePt d a m - latticePt d a m₀‖ then
        (1 + ‖latticePt d a m - latticePt d a m₀‖) ^ (-s) else 0)
      = ∑ m ∈ K, f (m - m₀) := sum_congr rfl fun m _ => by simp only [f, latticePt_sub]
    _ = ∑ m ∈ K.image (fun m => m - m₀), f m := (sum_image hinj).symm
    _ ≤ ∑' m, f m := hfs.sum_le_tsum _ (fun m _ => hf0 m)

/-- **Near-band counting**: `#{m∈K : |am-am₀| ≤ R} ≤ (1+R)^s·T_s` (`R, s ≥ 0`), uniformly in `K`, `m₀`. -/
theorem lattice_near_card_le {a s R : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (hR : 0 ≤ R)
    (K : Finset (Fin d → ℤ)) (m₀ : Fin d → ℤ) :
    ∑ m ∈ K, (if ‖latticePt d a m - latticePt d a m₀‖ ≤ R then (1 : ℝ) else 0) ≤
      (1 + R) ^ s * ∑' m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-s) := by
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg d) hs.le
  refine le_trans (sum_le_sum fun m _ => ?_) (by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (lattice_decay_rowsum_le ha hs K m₀) (by positivity))
  split_ifs with h
  · have h1 : (1 + R) ^ (-s) ≤ (1 + ‖latticePt d a m - latticePt d a m₀‖) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : (1 + R) ^ s * (1 + R) ^ (-s) = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    calc (1 : ℝ) = (1 + R) ^ s * (1 + R) ^ (-s) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · positivity

/-- The band kernel: `δ` on the band `|am-al| ≤ R`, `C(1+|am-al|)^{-s}` off it. -/
def bandKernel (a s R δ C : ℝ) (m l : Fin d → ℤ) : ℝ :=
  if ‖latticePt d a m - latticePt d a l‖ ≤ R then δ else C * (1 + ‖latticePt d a m - latticePt d a l‖) ^ (-s)

lemma bandKernel_nonneg {a s R δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (m l : Fin d → ℤ) :
    0 ≤ bandKernel a s R δ C m l := by
  unfold bandKernel; split_ifs <;> positivity

lemma bandKernel_symm (a s R δ C : ℝ) (m l : Fin d → ℤ) :
    bandKernel a s R δ C m l = bandKernel a s R δ C l m := by
  unfold bandKernel
  rw [← norm_neg (latticePt d a m - latticePt d a l), neg_sub]

/-- **Row sums of the band kernel**: `Σ_{l∈K}φ_{ml} ≤ δ(1+R)^sT_s + C·tail_s(R)`, uniformly in `K`, `m`. -/
theorem bandKernel_rowsum_le {a s R δ C : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hC : 0 ≤ C) (K : Finset (Fin d → ℤ)) (m : Fin d → ℤ) :
    ∑ l ∈ K, bandKernel a s R δ C m l ≤
      δ * ((1 + R) ^ s * ∑' n : Fin d → ℤ, (1 + ‖latticePt d a n‖) ^ (-s)) + C * latticeTail (d := d) a s R := by
  have hsplit : ∀ l, bandKernel a s R δ C m l =
      δ * (if ‖latticePt d a l - latticePt d a m‖ ≤ R then (1 : ℝ) else 0) +
        C * (if R < ‖latticePt d a l - latticePt d a m‖ then
          (1 + ‖latticePt d a l - latticePt d a m‖) ^ (-s) else 0) := fun l => by
    rw [bandKernel_symm]; unfold bandKernel
    by_cases h : ‖latticePt d a l - latticePt d a m‖ ≤ R
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]
  simp_rw [hsplit]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (lattice_near_card_le ha hs hR K m) hδ)
    (mul_le_mul_of_nonneg_left (lattice_far_rowsum_le ha hs R K m) hC)

/-- **Choice of band and near-band accuracy**: for every `η > 0` (and `C ≥ 0`) there are `R ≥ 0` and `δ > 0` with
row sums of the band kernel `≤ η` for every finite `K` and every row `m`; the same holds for every `δ' ∈ [0, δ]`. -/
theorem exists_band_rowsum_le {a s C η : ℝ} (ha : 0 < a) (hs : (d : ℝ) < s) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ R, 0 ≤ R ∧ ∃ δ, 0 < δ ∧ ∀ δ', 0 ≤ δ' → δ' ≤ δ → ∀ (K : Finset (Fin d → ℤ)) (m : Fin d → ℤ),
      ∑ l ∈ K, bandKernel a s R δ' C m l ≤ η := by
  have hT := tendsto_latticeTail (d := d) ha hs
  have hev : ∀ᶠ R in atTop, C * latticeTail (d := d) a s R < η / 2 := by
    have := (hT.const_mul C)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := (hev.and (eventually_ge_atTop 0)).exists
  set T := ∑' n : Fin d → ℤ, (1 + ‖latticePt d a n‖) ^ (-s)
  set M := (1 + R) ^ s * T
  have hM : 0 ≤ M := mul_nonneg (by have := hR.2; positivity) (lattice_decay_tsum_nonneg a s)
  refine ⟨R, hR.2, η / 2 / (M + 1), by positivity, fun δ' hδ0 hδ K m => ?_⟩
  refine (bandKernel_rowsum_le ha hs hR.2 hδ0 hC K m).trans ?_
  have h1 : δ' * M ≤ η / 2 := by
    calc δ' * M ≤ η / 2 / (M + 1) * (M + 1) := by
          apply mul_le_mul hδ (by linarith) hM (by positivity)
      _ = η / 2 := div_mul_cancel₀ _ (by linarith)
  linarith [hR.1]

open Matrix

/-- **Norm of a whitening matrix**: if `S^*AS = 1` and `Re v^*Av ≥ c|v|²` for all `v`, then `c|Sz|² ≤ |z|²`. -/
theorem whiten_normSq_le {n : Type*} [Fintype n] [DecidableEq n] {A S : Matrix n n ℂ} (hS : Sᴴ * A * S = 1) {c : ℝ}
    (hA : ∀ v : n → ℂ, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re) (z : n → ℂ) :
    c * (star (S *ᵥ z) ⬝ᵥ (S *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  have e : star (S *ᵥ z) ⬝ᵥ (A *ᵥ (S *ᵥ z)) = star z ⬝ᵥ z := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec,
      hS, one_mulVec]
  have := hA (S *ᵥ z)
  rwa [e] at this

/-- `(star v ⬝ᵥ v).re = Σ_j |v_j|²`. -/
lemma re_star_dot_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ j, ‖v j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Isometries preserve the norm**: if `D^*D = 1` then `|Dy|² = |y|²`. -/
theorem unitary_normSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {D : Matrix m n ℂ} (hD : Dᴴ * D = 1)
    (y : n → ℂ) : star (D *ᵥ y) ⬝ᵥ (D *ᵥ y) = star y ⬝ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, hD, one_mulVec]

/-- **`ℓ¹` versus `ℓ²`**: `(Σ_j|y_j|)² ≤ p·Σ_j|y_j|²`. -/
theorem l1_sq_le {n : Type*} [Fintype n] (y : n → ℂ) :
    (∑ j, ‖y j‖) ^ 2 ≤ Fintype.card n * ∑ j, ‖y j‖ ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- **The `ℓ¹` error weight of the normalised coefficient vectors**: if `S^*AS = 1`, `A ≥ c·I` and `D^*D = 1`,
then `c·‖DSz‖₁² ≤ p·|z|²` (`c ≥ 0`). With `A = G'_h(k)` and `c = λ_min(G'_h(k))` this bounds the error weight
`β_k` of `schur_lattice_two` by `p|z|²/λ_min`. -/
theorem whiten_l1_sq_le {n : Type*} [Fintype n] [DecidableEq n] {A S D : Matrix n n ℂ} (hS : Sᴴ * A * S = 1) {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ v : n → ℂ, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re) (hD : Dᴴ * D = 1)
    (z : n → ℂ) :
    c * (∑ j, ‖(D *ᵥ (S *ᵥ z)) j‖) ^ 2 ≤ Fintype.card n * ∑ j, ‖z j‖ ^ 2 := by
  have h1 := whiten_normSq_le hS hA z
  have h2 := unitary_normSq hD (S *ᵥ z)
  have h3 := l1_sq_le (D *ᵥ (S *ᵥ z))
  rw [← re_star_dot_self (D *ᵥ (S *ᵥ z)), h2] at h3
  rw [← re_star_dot_self z]
  calc c * (∑ j, ‖(D *ᵥ (S *ᵥ z)) j‖) ^ 2
      ≤ c * (Fintype.card n * (star (S *ᵥ z) ⬝ᵥ (S *ᵥ z)).re) := mul_le_mul_of_nonneg_left h3 hc
    _ = Fintype.card n * (c * (star (S *ᵥ z) ⬝ᵥ (S *ᵥ z)).re) := by ring
    _ ≤ Fintype.card n * (star z ⬝ᵥ z).re := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- **Cauchy-Schwarz for `ℂ^p`**: `|z^*w| ≤ |z||w|`. -/
theorem norm_star_dot_le {n : Type*} [Fintype n] (z w : n → ℂ) :
    ‖star z ⬝ᵥ w‖ ≤ √(∑ j, ‖z j‖ ^ 2) * √(∑ j, ‖w j‖ ^ 2) := by
  calc ‖star z ⬝ᵥ w‖ ≤ ∑ j, ‖z j‖ * ‖w j‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **Far band against the Laurent section**: if `|X| ≤ C₁w|z||z'|` and `|T| ≤ C₂w`, then
`|X - Re((z^*z')T)| ≤ (C₁+C₂)w|z||z'|`. -/
theorem far_sub_laurent_le {n : Type*} [Fintype n] {X C₁ C₂ w : ℝ} {T : ℂ} (z z' : n → ℂ)
    (hX : |X| ≤ C₁ * w * √(∑ j, ‖z j‖ ^ 2) * √(∑ j, ‖z' j‖ ^ 2)) (hT : ‖T‖ ≤ C₂ * w) :
    |X - ((star z ⬝ᵥ z') * T).re| ≤ (C₁ + C₂) * w * √(∑ j, ‖z j‖ ^ 2) * √(∑ j, ‖z' j‖ ^ 2) := by
  have h1 : |((star z ⬝ᵥ z') * T).re| ≤ C₂ * w * √(∑ j, ‖z j‖ ^ 2) * √(∑ j, ‖z' j‖ ^ 2) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    calc ‖star z ⬝ᵥ z'‖ * ‖T‖ ≤ (√(∑ j, ‖z j‖ ^ 2) * √(∑ j, ‖z' j‖ ^ 2)) * (C₂ * w) :=
          mul_le_mul (norm_star_dot_le z z') hT (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc |X - ((star z ⬝ᵥ z') * T).re| ≤ |X| + |((star z ⬝ᵥ z') * T).re| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **`gd-lem:taperc`(3) with the sharp constant, band form**: if the real block form `X_{kl}` is within
`δ|z_k||z_l|` of the Laurent block `Re(z_k^*z_l)ĉ(l-k)/ĉ(0)` on the band `|k-l| ≤ R` and within
`C(1+|k-l|)^{-s}|z_k||z_l|` off it (frequencies `k = (2π/L)m`), then
`Σ_{k,l∈S}X_{kl} ≤ (L^dB²/∫χ² + δ(1+R)^sT_s + C·tail_s(R))Σ_k|z_k|²`. -/
theorem block_gram_le_band {p : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hsupp : Function.support χ ⊆ GaussianLean.Taper.cube a L) (hpos : 0 < ∫ x, χ x ^ 2)
    {s R δ C : ℝ} (hs : (d : ℝ) < s) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (S : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → Fin p → ℂ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (hX : ∀ k ∈ S, ∀ l ∈ S, |X k l - ((star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re| ≤
        bandKernel (2 * π / L) s R δ C k l * √(∑ j, ‖z k j‖ ^ 2) * √(∑ j, ‖z l j‖ ^ 2)) :
    ∑ k ∈ S, ∑ l ∈ S, X k l ≤ (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) +
      (δ * ((1 + R) ^ s * ∑' n : Fin d → ℤ, (1 + ‖latticePt d (2 * π / L) n‖) ^ (-s)) +
        C * latticeTail (d := d) (2 * π / L) s R)) * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 :=
  block_gram_le_sharp a hL hc hB hsupp hpos S z X _ (fun k l => bandKernel_nonneg hδ hC k l)
    (bandKernel_symm _ _ _ _ _) (fun k _ => bandKernel_rowsum_le (by positivity) hs hR hδ hC S k) hX

/-- **The sharp constant up to `η`**: for every `η > 0` there are a band `R ≥ 0` and an accuracy `δ > 0` such that
any block form within `δ'|z_k||z_l|` (`δ' ≤ δ`) of the Laurent section on the band and within
`C(1+|k-l|)^{-s}|z_k||z_l|` off it satisfies `Σ_{k,l∈S}X_{kl} ≤ (L^dB²/∫χ² + η)Σ_k|z_k|²`, for every finite `S`. -/
theorem exists_band_block_gram_le {p : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hsupp : Function.support χ ⊆ GaussianLean.Taper.cube a L) (hpos : 0 < ∫ x, χ x ^ 2)
    {s C η : ℝ} (hs : (d : ℝ) < s) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ R, 0 ≤ R ∧ ∃ δ, 0 < δ ∧ ∀ δ', 0 ≤ δ' → δ' ≤ δ →
      ∀ (S : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → Fin p → ℂ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℝ),
      (∀ k ∈ S, ∀ l ∈ S, |X k l - ((star (z k) ⬝ᵥ z l) *
        (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0)).re| ≤
        bandKernel (2 * π / L) s R δ' C k l * √(∑ j, ‖z k j‖ ^ 2) * √(∑ j, ‖z l j‖ ^ 2)) →
      ∑ k ∈ S, ∑ l ∈ S, X k l ≤ (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 := by
  obtain ⟨R, hR, δ, hδ, H⟩ := exists_band_rowsum_le (d := d) (a := 2 * π / L) (by positivity) hs hC hη
  exact ⟨R, hR, δ, hδ, fun δ' hδ0 hδ' S z X hX =>
    block_gram_le_sharp a hL hc hB hsupp hpos S z X _ (fun k l => bandKernel_nonneg hδ0 hC k l)
      (bandKernel_symm _ _ _ _ _) (fun k _ => H δ' hδ0 hδ' S k) hX⟩

/-- **Decay of the Laurent section** on the frequency lattice: for a taper `χ` with `∫χ² > 0` and every `s`,
`|ĉ(λ_l - λ_k)/ĉ(0)| ≤ C(1+|λ_k - λ_l|)^{-s}`, `λ_m = (2π/L)m`. -/
theorem chat_ratio_decay {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : GaussianLean.Taper.IsTaper χ)
    (hpos : 0 < ∫ x, χ x ^ 2) (L s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ k l : Fin d → ℤ,
      ‖GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
          GaussianLean.Taper.chat χ 0‖ ≤
        C * (1 + ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖) ^ (-s) := by
  obtain ⟨C, hC, h⟩ := GaussianLean.TaperGrid.chat_decay hχ s
  refine ⟨C / ∫ x, χ x ^ 2, by positivity, fun k l => ?_⟩
  rw [norm_div, GaussianLean.Taper.chat_zero, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_le_iff₀ hpos]
  have e : ‖GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k‖ =
      ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖ := by
    rw [lat_eq_latticePt, lat_eq_latticePt, ← norm_neg, neg_sub]
  refine (h _).trans (le_of_eq ?_)
  rw [e]; field_simp

/-- **`gd-lem:taperc`(3) with the sharp constant, interface for the whitened blocks**: let `χ` be a taper
(`∫χ² > 0`, `|χ| ≤ B`, supported in a cube of side `L`), `s > d`, `C₁ ≥ 0`. For every `η > 0` there are `R ≥ 0` and
`δ > 0` such that, for every finite `S` and block form `X` with
* (near band, `|λ_k - λ_l| ≤ R`) `|X_{kl} - Re(z_k^*z_l)ĉ(λ_l-λ_k)/ĉ(0)| ≤ δ|z_k||z_l|`,
* (far band, `|λ_k - λ_l| > R`) `|X_{kl}| ≤ C₁(1+|λ_k-λ_l|)^{-s}|z_k||z_l|` (`taperBlock_fam_whiten`),

`Σ_{k,l∈S}X_{kl} ≤ (L^dB²/∫χ² + η)Σ_k|z_k|²`. -/
theorem exists_band_block_gram_le_taper {p : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : GaussianLean.Taper.IsTaper χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hsupp : Function.support χ ⊆ GaussianLean.Taper.cube a L) (hpos : 0 < ∫ x, χ x ^ 2)
    {s C₁ η : ℝ} (hs : (d : ℝ) < s) (hC₁ : 0 ≤ C₁) (hη : 0 < η) :
    ∃ R, 0 ≤ R ∧ ∃ δ, 0 < δ ∧
      ∀ (S : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → Fin p → ℂ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℝ),
      (∀ k ∈ S, ∀ l ∈ S, ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖ ≤ R →
        |X k l - ((star (z k) ⬝ᵥ z l) *
          (GaussianLean.Taper.chat χ (GaussianLean.Taper.lat L l - GaussianLean.Taper.lat L k) /
            GaussianLean.Taper.chat χ 0)).re| ≤ δ * √(∑ j, ‖z k j‖ ^ 2) * √(∑ j, ‖z l j‖ ^ 2)) →
      (∀ k ∈ S, ∀ l ∈ S, R < ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖ →
        |X k l| ≤ C₁ * (1 + ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖) ^ (-s) *
          √(∑ j, ‖z k j‖ ^ 2) * √(∑ j, ‖z l j‖ ^ 2)) →
      ∑ k ∈ S, ∑ l ∈ S, X k l ≤ (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * ∑ k ∈ S, ∑ j, ‖z k j‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hT⟩ := chat_ratio_decay hχ hpos L s
  obtain ⟨R, hR, δ, hδ, H⟩ := exists_band_block_gram_le (p := p) a hL hχ.smooth.continuous hB hsupp hpos
    (s := s) (C := C₁ + C₂) hs (by positivity) hη
  refine ⟨R, hR, δ, hδ, fun S z X hnear hfar => H δ hδ.le le_rfl S z X fun k hk l hl => ?_⟩
  unfold bandKernel
  split_ifs with hkl
  · exact hnear k hk l hl hkl
  · have := far_sub_laurent_le (z k) (z l) (C₁ := C₁) (C₂ := C₂)
      (w := (1 + ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖) ^ (-s))
      (hfar k hk l hl (lt_of_not_ge hkl)) (hT k l)
    refine this.trans (le_of_eq ?_)
    ring

section Sandwich

open Matrix
open scoped ComplexOrder MatrixOrder

/-- A positive semidefinite complex matrix is `R^*R` (`R` its square root). -/
theorem posSemidef_eq_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P.PosSemidef) : ∃ R : Matrix n n ℂ, P = Rᴴ * R := by
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := ℂ)
  obtain ⟨X, hX, -, h3⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hP.isHermitian
    (QuasispectrumRestricts.nnreal_of_nonneg hP.nonneg)
  refine ⟨X, ?_⟩
  have : Xᴴ = X := hX.star_eq
  rw [this, h3]

/-- **Cauchy-Schwarz for a positive semidefinite form**: `|u^*Pv| ≤ √(u^*Pu)·√(v^*Pv)`. -/
theorem norm_psd_form_le {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (u v : n → ℂ) :
    ‖star u ⬝ᵥ (P *ᵥ v)‖ ≤ √((star u ⬝ᵥ (P *ᵥ u)).re) * √((star v ⬝ᵥ (P *ᵥ v)).re) := by
  obtain ⟨R, rfl⟩ := posSemidef_eq_conjTranspose_mul hP
  have e : ∀ x y : n → ℂ, star x ⬝ᵥ ((Rᴴ * R) *ᵥ y) = star (R *ᵥ x) ⬝ᵥ (R *ᵥ y) := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, dotProduct_mulVec, vecMul_conjTranspose]
  rw [e, e, e, re_star_dot_self, re_star_dot_self]
  exact norm_star_dot_le _ _

/-- **Relative perturbation of a Hermitian form** (the near-band step "`G'_h(ω) ≈ G'_h(k)`"): if
`(1-ε)A ≤ B ≤ (1+ε)A` in the Loewner order (`ε ≥ 0`), then `|u^*(B-A)v| ≤ ε√(u^*Au)√(v^*Av)`. -/
theorem norm_sandwich_form_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h1 : ((1 + ε : ℂ) • A - B).PosSemidef) (h2 : (B - (1 - ε : ℂ) • A).PosSemidef)
    (u v : n → ℂ) :
    ‖star u ⬝ᵥ ((B - A) *ᵥ v)‖ ≤ ε * √((star u ⬝ᵥ (A *ᵥ u)).re) * √((star v ⬝ᵥ (A *ᵥ v)).re) := by
  set Q := (1 + ε : ℂ) • A - B
  set P := B - (1 - ε : ℂ) • A
  have hBA : B - A = (1 / 2 : ℂ) • (P - Q) := by
    simp only [P, Q]; module
  have hPQ : ∀ x : n → ℂ, (star x ⬝ᵥ (P *ᵥ x)).re + (star x ⬝ᵥ (Q *ᵥ x)).re =
      2 * ε * (star x ⬝ᵥ (A *ᵥ x)).re := fun x => by
    rw [← Complex.add_re, ← dotProduct_add, ← add_mulVec]
    have : P + Q = ((2 * ε : ℝ) : ℂ) • A := by
      simp only [P, Q]; push_cast; module
    rw [this, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hu := hPQ u
  have hv := hPQ v
  set a := (star u ⬝ᵥ (P *ᵥ u)).re
  set b := (star v ⬝ᵥ (P *ᵥ v)).re
  set c := (star u ⬝ᵥ (Q *ᵥ u)).re
  set e := (star v ⬝ᵥ (Q *ᵥ v)).re
  have pu : 0 ≤ a := h2.re_dotProduct_nonneg u
  have qu : 0 ≤ c := h1.re_dotProduct_nonneg u
  have pv : 0 ≤ b := h2.re_dotProduct_nonneg v
  have qv : 0 ≤ e := h1.re_dotProduct_nonneg v
  have hP := norm_psd_form_le h2 u v
  have hQ := norm_psd_form_le h1 u v
  have hsplit : ‖star u ⬝ᵥ ((B - A) *ᵥ v)‖ ≤
      (‖star u ⬝ᵥ (P *ᵥ v)‖ + ‖star u ⬝ᵥ (Q *ᵥ v)‖) / 2 := by
    rw [hBA, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec, dotProduct_sub, norm_mul]
    have := norm_sub_le (star u ⬝ᵥ (P *ᵥ v)) (star u ⬝ᵥ (Q *ᵥ v))
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  -- `√a√b + √c√e ≤ √(a+c)√(b+e)`
  have hcs : √a * √b + √c * √e ≤ √(a + c) * √(b + e) := by
    rw [← Real.sqrt_mul (add_nonneg pu qu)]
    apply Real.le_sqrt_of_sq_le
    have ha := Real.sq_sqrt pu
    have hb := Real.sq_sqrt pv
    have hc := Real.sq_sqrt qu
    have he := Real.sq_sqrt qv
    nlinarith [sq_nonneg (√a * √e - √c * √b)]
  have hfin : √(a + c) * √(b + e) / 2 =
      ε * √((star u ⬝ᵥ (A *ᵥ u)).re) * √((star v ⬝ᵥ (A *ᵥ v)).re) := by
    rw [hu, hv]
    rcases hε.lt_or_eq with hpos | h0
    · rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * ε by positivity) (star u ⬝ᵥ (A *ᵥ u)).re,
        Real.sqrt_mul (show (0 : ℝ) ≤ 2 * ε by positivity) (star v ⬝ᵥ (A *ᵥ v)).re]
      have h2e := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * ε by positivity)
      linear_combination (√((star u ⬝ᵥ (A *ᵥ u)).re) * √((star v ⬝ᵥ (A *ᵥ v)).re) / 2) * h2e
    · rw [← h0]; simp
  calc ‖star u ⬝ᵥ ((B - A) *ᵥ v)‖ ≤ (√a * √b + √c * √e) / 2 := by linarith
    _ ≤ √(a + c) * √(b + e) / 2 := by linarith
    _ = _ := hfin

/-- A Hermitian complex matrix with nonnegative quadratic form is positive semidefinite. -/
lemma posSemidef_of_re_quad {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h : ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  rw [Complex.nonneg_iff]
  exact ⟨h x, (hM.im_star_dotProduct_mulVec_self x).symm⟩

/-- **Relative perturbation of a Hermitian form, quadratic-form hypotheses**: if `A, B` are Hermitian and
`(1-ε)u^*Au ≤ u^*Bu ≤ (1+ε)u^*Au` for all `u` (`ε ≥ 0`), then `|u^*(B-A)v| ≤ ε√(u^*Au)√(v^*Av)`. -/
theorem norm_sandwich_quad_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ y : n → ℂ, (star y ⬝ᵥ (B *ᵥ y)).re ≤ (1 + ε) * (star y ⬝ᵥ (A *ᵥ y)).re)
    (h2 : ∀ y : n → ℂ, (1 - ε) * (star y ⬝ᵥ (A *ᵥ y)).re ≤ (star y ⬝ᵥ (B *ᵥ y)).re) (u v : n → ℂ) :
    ‖star u ⬝ᵥ ((B - A) *ᵥ v)‖ ≤ ε * √((star u ⬝ᵥ (A *ᵥ u)).re) * √((star v ⬝ᵥ (A *ᵥ v)).re) := by
  have hr : ∀ c : ℝ, ((c : ℂ) • A).IsHermitian := fun c => by
    rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  refine norm_sandwich_form_le hε (posSemidef_of_re_quad ?_ fun y => ?_)
    (posSemidef_of_re_quad ?_ fun y => ?_) u v
  · have := (hr (1 + ε)).sub hB; push_cast at this; exact this
  · rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((1 : ℂ) + ε) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    linarith [h1 y]
  · have := hB.sub (hr (1 - ε)); push_cast at this; exact this
  · rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((1 : ℂ) - ε) = ((1 - ε : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    linarith [h2 y]

end Sandwich

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open Matrix
open scoped ComplexOrder

variable {d p : ℕ} (P : PerPattern d p)

/-- **Slow variation of `G'_h` in the Hermitian-form sense** (the near-band step "`G'_h(ω) ≈ G'_h(κ)`" of l.472-474):
if `(1-ε)f(κ_q) ≤ f(ω_q) ≤ (1+ε)f(κ_q)` on all aliases (`f > 0` there, `ε ≥ 0`), then
`|u^*(G'_h(ω) - G'_h(κ))v| ≤ ε√(u^*G'_h(κ)u)√(v^*G'_h(κ)v)`. -/
theorem norm_Gp_sub_le (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω κ : Fin d → ℝ}
    (hω : Summable fun k => f (P.als h ω k)) (hκ : Summable fun k => f (P.als h κ k))
    (hpω : ∀ k, 0 < f (P.als h ω k)) (hpκ : ∀ k, 0 < f (P.als h κ k)) {ε : ℝ} (hε : 0 ≤ ε)
    (hup : ∀ k, f (P.als h ω k) ≤ (1 + ε) * f (P.als h κ k))
    (hlo : ∀ k, (1 - ε) * f (P.als h κ k) ≤ f (P.als h ω k)) (u v : Fin p → ℂ) :
    ‖star u ⬝ᵥ ((P.Gp h f ω - P.Gp h f κ) *ᵥ v)‖ ≤
      ε * √((star u ⬝ᵥ (P.Gp h f κ *ᵥ u)).re) * √((star v ⬝ᵥ (P.Gp h f κ *ᵥ v)).re) := by
  refine norm_sandwich_quad_le (P.Gp_posDef hD hh hκ hpκ).isHermitian (P.Gp_posDef hD hh hω hpω).isHermitian
    hε (fun y => P.quad_Gp_le hh hω hκ hup y) (fun y => ?_) u v
  rw [P.quad_Gp hh hω, P.quad_Gp hh hκ, Complex.ofReal_re, Complex.ofReal_re, ← tsum_mul_left]
  have hs1 : Summable fun k => f (P.als h ω k) * Complex.normSq (P.uq k y) := by
    simpa only [P.zq_Dph hh] using P.summable_quad hω (P.Dph h ω *ᵥ y)
  have hs2 : Summable fun k => f (P.als h κ k) * Complex.normSq (P.uq k y) := by
    simpa only [P.zq_Dph hh] using P.summable_quad hκ (P.Dph h κ *ᵥ y)
  refine Summable.tsum_le_tsum (fun k => ?_) (hs2.mul_left _) hs1
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hlo k) (Complex.normSq_nonneg _)

/-- **Whitened form of `norm_Gp_sub_le`**: with `S^*G'_h(κ)S = 1`,
`|(Sz)^*(G'_h(ω) - G'_h(κ))(Sz')| ≤ ε|z||z'|`. -/
theorem norm_Gp_sub_whiten_le (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω κ : Fin d → ℝ}
    (hω : Summable fun k => f (P.als h ω k)) (hκ : Summable fun k => f (P.als h κ k))
    (hpω : ∀ k, 0 < f (P.als h ω k)) (hpκ : ∀ k, 0 < f (P.als h κ k)) {ε : ℝ} (hε : 0 ≤ ε)
    (hup : ∀ k, f (P.als h ω k) ≤ (1 + ε) * f (P.als h κ k))
    (hlo : ∀ k, (1 - ε) * f (P.als h κ k) ≤ f (P.als h ω k)) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : Sᴴ * P.Gp h f κ * S = 1) (z z' : Fin p → ℂ) :
    ‖star (S *ᵥ z) ⬝ᵥ ((P.Gp h f ω - P.Gp h f κ) *ᵥ (S *ᵥ z'))‖ ≤
      ε * √(∑ j, ‖z j‖ ^ 2) * √(∑ j, ‖z' j‖ ^ 2) := by
  have e : ∀ x : Fin p → ℂ, star (S *ᵥ x) ⬝ᵥ (P.Gp h f κ *ᵥ (S *ᵥ x)) = star x ⬝ᵥ x := fun x => by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec, hS, one_mulVec]
  have H := P.norm_Gp_sub_le hD hh hω hκ hpω hpκ hε hup hlo (S *ᵥ z) (S *ᵥ z')
  rwa [e, e, re_star_dot_self, re_star_dot_self] at H

/-- **The sesquilinear form of `G_h`**: `y^*G_h(ω)y' = Σ_q f(ω_q)\bar z_q(y) z_q(y')`. -/
theorem bil_G {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (y y' : Fin p → ℂ) :
    star y ⬝ᵥ (P.G h f ω *ᵥ y') =
      ∑' k, (f (P.als h ω k) : ℂ) * ((starRingEnd ℂ) (P.zq h ω k y) * P.zq h ω k y') := by
  set F : (Fin d → ℤ) → ℝ := fun k => f (P.als h ω k)
  set w := P.wv h ω
  have hT : ∀ r s, Summable fun k =>
      (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y' s) := by
    intro r s
    refine Summable.of_norm_bounded (hs.abs.mul_right (‖y r‖ * ‖y' s‖)) fun k => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, w, PerPattern.norm_wv,
      mul_one]
    exact le_of_eq (by ring)
  have e1 : star y ⬝ᵥ (P.G h f ω *ᵥ y') = ∑ r, ∑ s, ∑' k,
      (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y' s) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [PerPattern.G_apply, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  rw [e1]
  have e2 : ∀ r, ∑ s, ∑' k, (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y' s) =
      ∑' k, ∑ s, (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y' s) := fun r =>
    (Summable.tsum_finsetSum fun s _ => hT r s).symm
  simp only [e2]
  rw [← Summable.tsum_finsetSum fun r _ => summable_sum fun s _ => hT r s]
  refine tsum_congr fun k => ?_
  have hz : (starRingEnd ℂ) (P.zq h ω k y) = ∑ r, (starRingEnd ℂ) (y r) * w k r := by
    simp only [PerPattern.zq, map_sum, map_mul, Complex.conj_conj, w]
  rw [hz, PerPattern.zq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [w, F]; ring

/-- **The sesquilinear form of `G'_h`, alias by alias**: `y^*G'_h(ω)y' = Σ_q f(ω_q)\bar u_q(y)u_q(y')`, with
phases `u_q` independent of `ω`. So `G'_h(ω) = U^*F(ω)U`, `F(ω) = diag f(ω_q)`: the factor `F(ω)^{1/2}U` varies with
`ω` only through the scalars `f(ω_q)`, which reduces the near-band block analysis to scalar densities `f(·_q)`. -/
theorem bil_Gp {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => f (P.als h ω k)) (y y' : Fin p → ℂ) :
    star y ⬝ᵥ (P.Gp h f ω *ᵥ y') =
      ∑' k, (f (P.als h ω k) : ℂ) * ((starRingEnd ℂ) (P.uq k y) * P.uq k y') := by
  have e : star y ⬝ᵥ (P.Gp h f ω *ᵥ y') =
      star (P.Dph h ω *ᵥ y) ⬝ᵥ (P.G h f ω *ᵥ (P.Dph h ω *ᵥ y')) := by
    rw [PerPattern.Gp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      vecMul_conjTranspose]
  rw [e, P.bil_G hs]
  simp only [P.zq_Dph hh]

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic

open Finset Real GaussianLean GaussianLean.Taper GaussianLean.TaperGrid

variable {d : ℕ}

/-- **`gd-lem:taperc`(3) on a shifted lattice, uniformly in the shift**: for `f` with `ass:tr-density`(i)-(ii) and a
nonzero taper `χ` (`|χ| ≤ B`, supported in a cube of side `L`), for every `η > 0` there is `ρ` such that for every
shift `v` and every finite `S` with `|λ_n + v| ≥ ρ` on `S`,
`Re Σ_{k,l∈S}\bar c_kc_l G̃(λ_k+v, λ_l+v) ≤ (L^dB²/∫χ² + η)Σ|c_k|²`. With `v = v_q = (2π/h)B^{-⊤}q` this is the
per-alias scalar form of the block problem (`bil_Gp`: `G'_h(ω) = Σ_q f(ω_q)u_qu_q^*`, the density of alias `q` being
`f(· + v_q)`), with `ρ` uniform in `q` and `h`. -/
theorem gram_op_asymp_shift {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ v : EuclideanSpace ℝ (Fin d), ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n + v‖) →
      ∀ c : (Fin d → ℤ) → ℂ,
      (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * gramT f χ (lat L k + v) (lat L l + v)).re ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  intro η hη
  have hI2 : 0 < ∫ x, χ x ^ 2 := by
    have hN0 := integral_norm_sq_chiHat_pos hχ hne
    rw [integral_norm_sq_chiHat hχ] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨C1, hC1, hfar⟩ := qinner_normalized_le hf hχ.cplx hne' ((d : ℝ) + 1) (by positivity)
  obtain ⟨R, hR, δ, hδ, H⟩ := exists_band_block_gram_le_taper (p := 1) a hL hχ hB hsupp hI2
    (s := (d : ℝ) + 1) (C₁ := C1) (by linarith) hC1 hη
  obtain ⟨ρ, hρ⟩ := qinner_asymp hf hii hχ hne R hR δ hδ
  refine ⟨ρ, fun v S hS c => ?_⟩
  set z : (Fin d → ℤ) → Fin 1 → ℂ := fun k _ => c k
  have hz : ∀ k, √(∑ j, ‖z k j‖ ^ 2) = ‖c k‖ := fun k => by
    simp [z, Real.sqrt_sq (norm_nonneg _)]
  have hzz : ∀ k l, star (z k) ⬝ᵥ z l = (starRingEnd ℂ) (c k) * c l := fun k l => by
    simp [z, dotProduct]
  have hsub : ∀ k l : Fin d → ℤ, lat L k + v - (lat L l + v) = latticePt d (2 * π / L) k -
      latticePt d (2 * π / L) l := fun k l => by
    rw [add_sub_add_right_eq_sub, lat_eq_latticePt, lat_eq_latticePt]
  have key := H S z (fun k l => ((starRingEnd ℂ) (c k) * c l * gramT f χ (lat L k + v) (lat L l + v)).re)
    (fun k hk l hl hkl => ?_) (fun k hk l hl hkl => ?_)
  · rw [Complex.re_sum]
    simp only [Complex.re_sum]
    refine key.trans (le_of_eq ?_)
    simp [z]
  · rw [hz, hz, hzz, ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := hρ (lat L k + v) (lat L l + v) (hS k hk) (by rw [hsub]; exact hkl)
    rw [add_sub_add_right_eq_sub] at h1
    have h2 : ‖gramT f χ (lat L k + v) (lat L l + v) -
        chat χ (lat L l - lat L k) / chat χ 0‖ ≤ δ := by unfold gramT; exact h1
    calc ‖c k‖ * ‖c l‖ * ‖gramT f χ (lat L k + v) (lat L l + v) - chat χ (lat L l - lat L k) / chat χ 0‖
        ≤ ‖c k‖ * ‖c l‖ * δ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · rw [hz, hz]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := hfar (lat L k + v) (lat L l + v)
    rw [hsub] at h1
    have h2 : ‖gramT f χ (lat L k + v) (lat L l + v)‖ ≤
        C1 * (1 + ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖) ^ (-((d : ℝ) + 1)) := by
      rw [gramT, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact h1
    calc ‖c k‖ * ‖c l‖ * ‖gramT f χ (lat L k + v) (lat L l + v)‖
        ≤ ‖c k‖ * ‖c l‖ * (C1 * (1 + ‖latticePt d (2 * π / L) k - latticePt d (2 * π / L) l‖) ^
            (-((d : ℝ) + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

/-- **Unnormalised form of `gram_op_asymp_shift`**: under the same hypotheses, for every `η > 0` there is `ρ` with
`Re Σ_{k,l∈S}\bar c_kc_l⟨q_{λ_l+v}, q_{λ_k+v}⟩_{L²(f)} ≤ (L^dB²/∫χ² + η)Σ_k|c_k|²‖q_{λ_k+v}‖²_{L²(f)}` for every shift
`v` and finite `S` with `|λ_n + v| ≥ ρ`. (Substitute `c_k‖q_{λ_k+v}‖` into the normalised form.) -/
theorem qinner_form_le_shift {f : EuclideanSpace ℝ (Fin d) → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ v : EuclideanSpace ℝ (Fin d), ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n + v‖) →
      ∀ c : (Fin d → ℤ) → ℂ,
      (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l *
          qinner f (angFT (cplx χ)) (lat L k + v) (lat L l + v)).re ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) *
          ∑ n ∈ S, ‖c n‖ ^ 2 * qnorm f (angFT (cplx χ)) (lat L n + v) := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := gram_op_asymp_shift hf hii hχ hne a hL hsupp hB η hη
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨c0, hc0, hq⟩ := qnorm_ge hf hχ.cplx hne'
  refine ⟨ρ, fun v S hS c => ?_⟩
  set Nq : (Fin d → ℤ) → ℝ := fun n => qnorm f (angFT (cplx χ)) (lat L n + v)
  have hN : ∀ n, 0 < Nq n := fun n => lt_of_lt_of_le (mul_pos hc0 (hf.pos _)) (hq _)
  set c' : (Fin d → ℤ) → ℂ := fun n => c n * ((√(Nq n) : ℝ) : ℂ)
  have H := hρ v S hS c'
  have e1 : ∀ k l, (starRingEnd ℂ) (c' k) * c' l * gramT f χ (lat L k + v) (lat L l + v) =
      (starRingEnd ℂ) (c k) * c l * qinner f (angFT (cplx χ)) (lat L k + v) (lat L l + v) := fun k l => by
    have hs : (√(Nq k * Nq l) : ℝ) = √(Nq k) * √(Nq l) := Real.sqrt_mul (hN k).le _
    have hne0 : ((√(Nq k * Nq l) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (mul_pos (hN k) (hN l))).ne'
    simp only [c', gramT, map_mul, Complex.conj_ofReal]
    rw [mul_div_assoc', div_eq_iff hne0]
    simp only [Nq] at hs
    rw [hs]; push_cast; ring
  have e2 : ∀ n, ‖c' n‖ ^ 2 = ‖c n‖ ^ 2 * Nq n := fun n => by
    simp only [c', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hN n).le]
  simp only [e1, e2] at H
  exact H

end MLEJets.Periodic
