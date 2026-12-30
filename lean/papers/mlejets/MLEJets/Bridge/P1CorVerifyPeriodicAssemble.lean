import MLEJets.Bridge.P1CorVerifyPeriodicNumMain
import MLEJets.Bridge.P1CorVerifyPeriodicTaperHS

/-!
# `cor:verify`(b), periodic designs, part 38: assembly of the taper lower bound at fixed `h`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-478). Feeds the numerator main term
`taperCols_num_main` (part 35) into the HS test `taperCols_info_ge_sharp'` (part 37) with the block test
`𝔅 = blkSym(𝔅_m)`, `𝔅_m = S_m^*G'_h[g](k_m)S_m` (Hermitian family given by the caller; only its values on `K` are
constrained):

* `Gp_isHermitian`, `wBlk` (= `S_m^*G'_h[g](k_m)S_m`), `wBlk_isHermitian`: use `Bm := P.wBlk h g L S`,
  `hBm := P.wBlk_isHermitian h g L S`, `hBmK := fun _ _ => rfl` below;
* `qKap`, `qErr_eq` (`qErr y = ‖y‖₁²·qKap`), `qKap_nonneg`, **`qErr_eigvec_le`** (`qErr(DSu_i) ≤ (p/c)qKap`);
* `sum_abs_eig_sq_le`, `sum_sum_abs_eig_(sq_)le` (`Σ_mΣ_i|λ_{m,i}| ≤ √(p|K|T)`), `whiten_norm_le`, `sum_err_le`;
* **`numErr_le`**: the error of `taperCols_num_main` is `≤ ((p/c)qKap∫|g| + A^{-2}(C(1+c₀/h)^{-M'}+η))·√(p|K|T)`;
* `sq_div_le_of_abs_sub_le`, `rel_err_le`, `info_ge_of_rel_err` (algebra);
* **`taperCols_info_ge_main`**: with `T = Σ_{m∈K} Re tr(𝔅_m²)`, `a = A^{-2}∫|𝓕χ|²`, `Err` the error of part 35,
  `(aT − Err)²/(sharpG²·T) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` whenever `Err ≤ aT`;
* **`taperCols_info_ge_rel`**: if `coef·√(p|K|T) ≤ εaT` (`ε ≤ 1`, coef of `numErr_le`), then
  `(1−ε)²a²T/sharpG² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma Gp_isHermitian (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : (P.Gp h f ω).IsHermitian := by
  unfold PerPattern.Gp
  exact Matrix.isHermitian_conjTranspose_mul_mul _ (P.G_isHermitian h f ω)

/-- The whitened block `𝔅_m = S_m^*G'_h[g](k_m)S_m`, `k_m = (2π/L)m`. -/
def wBlk (h : ℝ) (g : (Fin d → ℝ) → ℝ) (L : ℝ) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (m : Fin d → ℤ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m

lemma wBlk_isHermitian (h : ℝ) (g : (Fin d → ℝ) → ℝ) (L : ℝ) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (m : Fin d → ℤ) : (P.wBlk h g L S m).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul _ (P.Gp_isHermitian h g _)

/-- The `h`-dependent factor of `qErr`: `qErr y = ‖y‖₁²·qKap`, `qKap = e(m+e) + me` (`e = O(A^{-1}h^{N-r})`,
`m = A^{-1}C_χ`). -/
def qKap (h r N Cχ : ℝ) : ℝ :=
  ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
    ((h ^ d * |P.B.det|)⁻¹ * Cχ + (h ^ d * |P.B.det|)⁻¹ *
      (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
    (h ^ d * |P.B.det|)⁻¹ * Cχ * ((h ^ d * |P.B.det|)⁻¹ *
      (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))

lemma qErr_eq (h r N Cχ : ℝ) (y : Fin p → ℂ) : P.qErr h r N Cχ y = nrm1 y ^ 2 * P.qKap h r N Cχ := by
  unfold PerPattern.qErr PerPattern.qKap; ring

lemma qKap_nonneg {h r N Cχ : ℝ} (hh : 0 < h) (hCχ : 0 ≤ Cχ) : 0 ≤ P.qKap h r N Cχ := by
  have hA : 0 ≤ (h ^ d * |P.B.det|)⁻¹ := by positivity
  have hb : 0 ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h := by positivity
  have he : 0 ≤ (h ^ d * |P.B.det|)⁻¹ * (Cχ * (Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) :=
    mul_nonneg hA (mul_nonneg (mul_nonneg hCχ (Real.rpow_nonneg hb _))
      (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (GaussianLean.foldOneConst_nonneg zero_le_one)))
  have hm : 0 ≤ (h ^ d * |P.B.det|)⁻¹ * Cχ := mul_nonneg hA hCχ
  unfold PerPattern.qKap
  positivity

/-- **The `qErr`-error at a whitened eigenvector**: `qErr(D S u_i) ≤ (p/c)·qKap` when `S^*G'_h[f]S = 1`,
`G'_h[f] ⪰ c`. -/
lemma qErr_eigvec_le {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {f : (Fin d → ℝ) → ℝ} {r N Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (ω : Fin d → ℝ) {S : Matrix (Fin p) (Fin p) ℂ} (hS : Sᴴ * P.Gp h f ω * S = 1)
    (hA : ∀ v : Fin p → ℂ, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f ω *ᵥ v)).re)
    {Bm : Matrix (Fin p) (Fin p) ℂ} (hBm : Bm.IsHermitian) (i : Fin p) :
    P.qErr h r N Cχ (P.Dph h ω *ᵥ (S *ᵥ fun r => (hBm.eigenvectorUnitary : Matrix _ _ ℂ) r i)) ≤
      p / c * P.qKap h r N Cχ := by
  have H := P.sum_nrm1_sq_le hc ({()} : Finset Unit) (fun _ => ω) (fun _ => S) (fun _ _ => hS) (fun _ _ => hA)
    (fun _ => fun r => (hBm.eigenvectorUnitary : Matrix _ _ ℂ) r i)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul, star_dot_eigvec hBm i,
    Complex.one_re, mul_one] at H
  rw [qErr_eq]
  exact mul_le_mul_of_nonneg_right H (P.qKap_nonneg hh hCχ)

omit P in
lemma sq_div_le_of_abs_sub_le {X a T Er G I : ℝ} (hX : |X - a * T| ≤ Er) (hE : Er ≤ a * T) (hT : 0 ≤ T)
    (hI : X ^ 2 / (G ^ 2 * T) ≤ I) : (a * T - Er) ^ 2 / (G ^ 2 * T) ≤ I := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hI
  have h0 : 0 ≤ a * T - Er := by linarith
  have h1 : a * T - Er ≤ |X| := by
    have := (abs_sub_le_iff.mp hX).2
    linarith [le_abs_self X]
  calc (a * T - Er) ^ 2 ≤ |X| ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = X ^ 2 := sq_abs X

omit P in
/-- `(Σ_i|λ_i|)² ≤ p·Re tr(N²)` for Hermitian `N` (Cauchy--Schwarz). -/
lemma sum_abs_eig_sq_le {N : Matrix (Fin p) (Fin p) ℂ} (hN : N.IsHermitian) :
    (∑ i, |hN.eigenvalues i|) ^ 2 ≤ p * (N * N).trace.re := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |hN.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at h1
  rw [herm_trace_sq_eq hN, Complex.re_sum]
  simpa only [Complex.ofReal_re] using h1

omit P in
/-- Summed over blocks: `(Σ_{m∈K}Σ_i|λ_{m,i}|)² ≤ p·|K|·Σ_{m∈K}Re tr(𝔅_m²)`. Controls the `η`- and
`(1+c₀/h)^{-M'}`-errors of `taperCols_num_main` relative to the main term `A^{-2}N·T` once `T ≳ |K|`. -/
lemma sum_sum_abs_eig_sq_le (K : Finset (Fin d → ℤ)) {Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ}
    (hBm : ∀ m, (Bm m).IsHermitian) :
    (∑ m ∈ K, ∑ i, |(hBm m).eigenvalues i|) ^ 2 ≤ p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ)) (fun m => ∑ i, |(hBm m).eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  calc _ ≤ _ := h1
    _ ≤ (K.card : ℝ) * ∑ m ∈ K, (p : ℝ) * (Bm m * Bm m).trace.re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => sum_abs_eig_sq_le (hBm m)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

omit P in
lemma sum_sum_abs_eig_le (K : Finset (Fin d → ℤ)) {Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ}
    (hBm : ∀ m, (Bm m).IsHermitian) :
    ∑ m ∈ K, ∑ i, |(hBm m).eigenvalues i| ≤ √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) :=
  Real.le_sqrt_of_sq_le (sum_sum_abs_eig_sq_le K hBm)

omit P in
/-- Whitening bound: `S^*GS = 1` and `G ⪰ c` give `c‖Su‖² ≤ ‖u‖²` (feeds `nrm1`-bounds in `qErr`). -/
lemma whiten_norm_le {G S : Matrix (Fin p) (Fin p) ℂ} {c : ℝ} (hS : Sᴴ * G * S = 1)
    (hc : ∀ v : Fin p → ℂ, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (G *ᵥ v)).re) (u : Fin p → ℂ) :
    c * (star (S *ᵥ u) ⬝ᵥ (S *ᵥ u)).re ≤ (star u ⬝ᵥ u).re := by
  refine (hc _).trans (le_of_eq ?_)
  have : star (S *ᵥ u) ⬝ᵥ (G *ᵥ (S *ᵥ u)) = star u ⬝ᵥ ((Sᴴ * G * S) *ᵥ u) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [this, hS, Matrix.one_mulVec]

omit P in
/-- Relative-error form for the liminf: if `|X − aT| ≤ εaT` (`0 ≤ ε ≤ 1`, `0 ≤ a`, `0 < T`) and
`X²/(G²T) ≤ I`, then `(1−ε)²a²T/G² ≤ I`. -/
lemma info_ge_of_rel_err {X a T ε G I : ℝ} (hX : |X - a * T| ≤ ε * (a * T)) (hε : ε ≤ 1) (ha : 0 ≤ a)
    (hT : 0 < T) (hI : X ^ 2 / (G ^ 2 * T) ≤ I) : (1 - ε) ^ 2 * a ^ 2 * T / G ^ 2 ≤ I := by
  have h := sq_div_le_of_abs_sub_le hX (by nlinarith [mul_nonneg ha hT.le]) hT.le hI
  refine le_trans (le_of_eq ?_) h
  rcases eq_or_ne G 0 with hG | hG
  · simp [hG]
  · field_simp

omit P in
/-- Relative-error lower bound for the conclusion of `taperCols_info_ge_main`: if `Err ≤ εaT`, then
`(1−ε)²a²T/G² ≤ (aT − Err)²/(G²T)`. -/
lemma rel_err_le {a T ε Er G : ℝ} (hE : Er ≤ ε * (a * T)) (hε : ε ≤ 1) (ha : 0 ≤ a) (hT : 0 < T) :
    (1 - ε) ^ 2 * a ^ 2 * T / G ^ 2 ≤ (a * T - Er) ^ 2 / (G ^ 2 * T) := by
  have h0 : 0 ≤ (1 - ε) * (a * T) := mul_nonneg (by linarith) (mul_nonneg ha hT.le)
  have h1 : (1 - ε) * (a * T) ≤ a * T - Er := by linarith
  have h2 : ((1 - ε) * (a * T)) ^ 2 ≤ (a * T - Er) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (1 - ε) ^ 2 * a ^ 2 * T / G ^ 2 = ((1 - ε) * (a * T)) ^ 2 / (G ^ 2 * T) := by
    rcases eq_or_ne G 0 with hG | hG
    · simp [hG]
    · field_simp
  rw [h3]
  exact div_le_div_of_nonneg_right h2 (by positivity)


omit P in
lemma sum_err_le {ι : Type*} (K : Finset ι) (lam q : ι → Fin p → ℝ) {κ X : ℝ}
    (hq : ∀ m ∈ K, ∀ i, q m i ≤ κ) :
    ∑ m ∈ K, (∑ i, |lam m i| * q m i + X * ∑ i, |lam m i|) ≤ (κ + X) * ∑ m ∈ K, ∑ i, |lam m i| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have k : ∑ i, |lam m i| * q m i ≤ ∑ i, |lam m i| * κ :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq m hm i) (abs_nonneg _)
  rw [← Finset.sum_mul] at k
  nlinarith [k]

/-- **The total numerator error of `taperCols_num_main`, in closed form**: with `G'_h[f](k_m) ⪰ c`, `S_m` whitening,
`Err ≤ ((p/c)·qKap·∫|g| + A^{-2}(C(1+c₀/h)^{-M'}+η))·√(p|K|·Σ_{m∈K}Re tr𝔅_m²)`. -/
theorem numErr_le {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {f g : (Fin d → ℝ) → ℝ} {r N Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    {C M' η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (L : ℝ) (K : Finset (Fin d → ℤ))
    (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1)
    (hA : ∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian) :
    ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErr h r N Cχ
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) ≤
      (p / c * P.qKap h r N Cχ * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η)) *
        √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) := by
  have hg0 : 0 ≤ ∫ ω, |g ω| := integral_nonneg fun _ => abs_nonneg _
  have hb : 0 ≤ 1 + Real.pi / (2 * √(frob P.Bᵀ)) / h := by positivity
  have hcoef : 0 ≤ p / c * P.qKap h r N Cχ * (∫ ω, |g ω|) +
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) := by
    have := P.qKap_nonneg (r := r) (N := N) hh hCχ
    have := Real.rpow_nonneg hb (-M')
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sum_abs_eig_le K hBm) hcoef)
  have := sum_err_le K (fun m i => (hBm m).eigenvalues i) (fun m i => P.qErr h r N Cχ
      (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
        ∫ ω, |g ω|) (κ := p / c * P.qKap h r N Cχ * (∫ ω, |g ω|))
      (X := (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η))
      (fun m hm i => mul_le_mul_of_nonneg_right
        (P.qErr_eigvec_le (r := r) (N := N) hh hc hCχ _ (hS m hm) (hA m hm) (hBm m) i) hg0)
  exact this

theorem taperCols_info_ge_main {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, ‖lat L m‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c →
      ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErr h r N Cχ
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) ≤
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re →
      ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re -
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErr h r N Cχ
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|)) ^ 2 /
        (P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c ^ 2 *
          ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, hA⟩ := P.taperCols_num_main hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := hA η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.taperCols_info_ge_sharp' hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨max ρ₁ ρ₂, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 hErr => ?_⟩
  have hT' : ((blkSym K e Bm) * (blkSym K e Bm)).trace.re = ∑ m ∈ K, (Bm m * Bm m).trace.re := by
    rw [trace_blkSym_sq, Complex.re_sum]
  have hI := hρ₂ hh hh1 hs hsa rr lam hcov hinj K hK (fun q m hm => (le_max_right _ _).trans (hKρ q m hm)) hc0 S hS
    hSc e hPD (GaussianLean.specCov_symm (μ := (volume : Measure E)) (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E)) (fun ω => g (WithLp.ofLp ω))) (blkSym_isHermitian K e hBm) (hT'.symm ▸ hT) hG0
  rw [hT'] at hI
  have hX := hρ₁ hh hh1 hs rr lam hcov hinj L K S e Bm hBm
    (fun m hm => by simpa only [WithLp.toLp_ofLp] using hK m hm)
    (fun m hm q => by
      have := (le_max_left _ _).trans (hKρ q m hm)
      simpa only [PerPattern.als, WithLp.toLp_add, WithLp.toLp_ofLp] using this) hS
  have hmain : ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re =
      ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    Finset.sum_congr rfl fun m hm => by rw [hBmK m hm]
  rw [hmain] at hX
  exact sq_div_le_of_abs_sub_le (by simpa only [mul_assoc] using hX) (by simpa only [mul_assoc] using hErr)
    hT.le hI

theorem taperCols_info_ge_rel {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg) (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFc : Continuous (angFT (cplx χ))) (hFr : GaussianLean.Taper.RapidDecay (angFT (cplx χ))) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), (∀ m ∈ K, ‖lat L m‖ ≤ Real.pi / (2 * √(frob P.Bᵀ)) / h) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p),
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef →
      ∀ (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      (∀ m ∈ K, Bm m = (S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m) →
      0 < ∑ m ∈ K, (Bm m * Bm m).trace.re →
      0 < P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c →
      ∀ {ε : ℝ}, ε ≤ 1 →
      (p / c * P.qKap h r N Cχ * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + Real.pi / (2 * √(frob P.Bᵀ)) / h) ^ (-M') + η)) *
        √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        P.sharpG h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c ^ 2 ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_main hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 {ε} hε hrel => ?_⟩
  have ha : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hErr := (P.numErr_le (r := r) (N := N) (g := g) hh hc0 hCχ hC0 hη.le L K S hS hSc Bm hBm (M' := M')).trans hrel
  have hε0 : ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    mul_le_of_le_one_left (mul_nonneg ha hT.le) hε
  exact (rel_err_le hErr hε ha hT).trans (hρ hh hh1 hs hsa rr lam hcov hinj K hK hKρ hc0 S hS hSc e hPD Bm hBm hBmK
    hT hG0 (hErr.trans hε0))

end MLEJets.Periodic.PerPattern
