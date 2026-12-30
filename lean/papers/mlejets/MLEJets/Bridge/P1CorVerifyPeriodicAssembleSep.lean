import MLEJets.Bridge.P1CorVerifyPeriodicNumSep

/-!
# `cor:verify`(b), periodic designs, part 46: the taper lower bound at fixed `h` with blocks in the shrunken cell

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-478). `TaperHS`/`Assemble` with the ball
hypothesis `|k_m| ≤ c₀/h` replaced by `KIn h t k_m` (`t > 0` free; for `k_m ∈ (1−δ)C_{h,Λ}`,
`t = δπ/(h‖Bᵀ‖_F^{1/2})`, `KIn_of_smul_cell`) and `c₀/h` by `t` in `qKap`, `sharpG` and the numerator error.

* `qKapS`, `sharpGS` (`qKap`, `sharpG` with `t`), `qErrS_eq`, `qKapS_nonneg`, `qErrS_eigvec_le`, `sharpG_eq_sharpGS`;
* **`taperCols_info_ge_sharp'_sep`**, **`numErr_le_sep`**, **`taperCols_info_ge_main_sep`**,
  **`taperCols_info_ge_rel_sep`**.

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

/-- `qKap` with the alias constant `t` in place of `c₀/h`. -/
def qKapS (h r N Cχ t : ℝ) : ℝ :=
  ((h ^ d * |P.B.det|)⁻¹ * (Cχ * t ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
    ((h ^ d * |P.B.det|)⁻¹ * Cχ + (h ^ d * |P.B.det|)⁻¹ *
      (Cχ * t ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
    (h ^ d * |P.B.det|)⁻¹ * Cχ * ((h ^ d * |P.B.det|)⁻¹ *
      (Cχ * t ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))

/-- `sharpG` with the alias constant `t` in place of `c₀/h`. -/
def sharpGS (h r N Cχ L Bχ Iχ η If : ℝ) (Kc : ℕ) (c t : ℝ) : ℝ :=
  (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * π) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 +
    (((h ^ d * |P.B.det|)⁻¹ * (Cχ * t ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
      ((h ^ d * |P.B.det|)⁻¹ * Cχ + (h ^ d * |P.B.det|)⁻¹ * (Cχ * t ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) +
      (h ^ d * |P.B.det|)⁻¹ * Cχ * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * t ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) * If * (Kc * (p / c))

lemma sharpG_eq_sharpGS (h r N Cχ L Bχ Iχ η If : ℝ) (Kc : ℕ) (c : ℝ) :
    P.sharpG h r N Cχ L Bχ Iχ η If Kc c = P.sharpGS h r N Cχ L Bχ Iχ η If Kc c (π / (2 * √(frob P.Bᵀ)) / h) :=
  rfl

lemma sharpGS_eq (h r N Cχ L Bχ Iχ η If : ℝ) (Kc : ℕ) (c t : ℝ) :
    P.sharpGS h r N Cχ L Bχ Iχ η If Kc c t =
      (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * π) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 +
        P.qKapS h r N Cχ t * If * (Kc * (p / c)) := by
  unfold sharpGS qKapS; ring

lemma qErrS_eq (h r N Cχ t : ℝ) (y : Fin p → ℂ) : P.qErrS h r N Cχ t y = nrm1 y ^ 2 * P.qKapS h r N Cχ t := by
  unfold PerPattern.qErrS PerPattern.qKapS; ring

lemma qKapS_nonneg {h r N Cχ t : ℝ} (hh : 0 < h) (hCχ : 0 ≤ Cχ) (ht : 0 ≤ t) : 0 ≤ P.qKapS h r N Cχ t := by
  have hA : 0 ≤ (h ^ d * |P.B.det|)⁻¹ := by positivity
  have he : 0 ≤ (h ^ d * |P.B.det|)⁻¹ * (Cχ * t ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) :=
    mul_nonneg hA (mul_nonneg (mul_nonneg hCχ (Real.rpow_nonneg ht _))
      (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (GaussianLean.foldOneConst_nonneg zero_le_one)))
  have hm : 0 ≤ (h ^ d * |P.B.det|)⁻¹ * Cχ := mul_nonneg hA hCχ
  unfold PerPattern.qKapS
  positivity

lemma qErrS_eigvec_le {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {f : (Fin d → ℝ) → ℝ} {r N Cχ t : ℝ} (hCχ : 0 ≤ Cχ)
    (ht : 0 ≤ t) (ω : Fin d → ℝ) {S : Matrix (Fin p) (Fin p) ℂ} (hS : Sᴴ * P.Gp h f ω * S = 1)
    (hA : ∀ v : Fin p → ℂ, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f ω *ᵥ v)).re)
    {Bm : Matrix (Fin p) (Fin p) ℂ} (hBm : Bm.IsHermitian) (i : Fin p) :
    P.qErrS h r N Cχ t (P.Dph h ω *ᵥ (S *ᵥ fun r => (hBm.eigenvectorUnitary : Matrix _ _ ℂ) r i)) ≤
      p / c * P.qKapS h r N Cχ t := by
  have H := P.sum_nrm1_sq_le hc ({()} : Finset Unit) (fun _ => ω) (fun _ => S) (fun _ _ => hS) (fun _ _ => hA)
    (fun _ => fun r => (hBm.eigenvectorUnitary : Matrix _ _ ℂ) r i)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul, star_dot_eigvec hBm i,
    Complex.one_re, mul_one] at H
  rw [qErrS_eq]
  exact mul_le_mul_of_nonneg_right H (P.qKapS_nonneg hh hCχ ht)

/-- **The lower half of `thm:gdperiodic` at fixed `h`, paper's constant**: as `taperCols_info_ge_sharp` with
denominator `sharpG²·Re tr(𝔅²)` (no factor `2`). -/
theorem taperCols_info_ge_sharp'_sep {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) (hc : Continuous (cplx χ))
    (hN : (d : ℝ) < N) (hg : Decay (cplx χ) N) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT (cplx χ) ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) → (∀ ω, Summable fun q => |f (P.als h ω q)|) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, cplx χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ q : Fin d → ℤ, ∀ m ∈ K, ρ ≤ ‖lat L m + WithLp.toLp 2 ((2 * Real.pi / h) • P.dual q)‖) →
      ∀ {c : ℝ}, 0 < c → ∀ S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ,
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      (∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re) →
      ∀ {M : ℕ} (e : Fin M ≃ K × Fin p) {Sd : Matrix (Fin n) (Fin n) ℝ},
      (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω))).PosDef → Sdᵀ = Sd →
      ∀ {Bc : Matrix (Fin M) (Fin M) ℂ}, Bc.IsHermitian → 0 < (Bc * Bc).trace.re →
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      (Bc * ((P.taperCols h (cplx χ) L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
          P.taperCols h (cplx χ) L rr lam K S e)).trace.re ^ 2 /
          (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t ^ 2 * (Bc * Bc).trace.re) ≤
        ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => f (WithLp.ofLp ω)))⁻¹ * Sd).trace := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := P.taperGram_sharp_op_sep hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hA {M} e {Sd} hSg hSd {Bc} hBh hBt
    hg0 => ?_⟩
  exact P.taperCols_info_ge' h (cplx χ) L rr lam K S hSg hSd hg0
    (fun z => hρ hh hh1 hs hsa rr lam hcov hinj K ht (fun m hm => (hK m hm).1) hKρ hc0 S hS hA z) e hBh hBt

/-- **The total numerator error of `taperCols_num_main`, in closed form**: with `G'_h[f](k_m) ⪰ c`, `S_m` whitening,
`Err ≤ ((p/c)·qKap·∫|g| + A^{-2}(C(1+c₀/h)^{-M'}+η))·√(p|K|·Σ_{m∈K}Re tr𝔅_m²)`. -/
theorem numErr_le_sep {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {f g : (Fin d → ℝ) → ℝ} {r N Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    {t C M' η : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hη : 0 ≤ η) (L : ℝ) (K : Finset (Fin d → ℤ))
    (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (hS : ∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1)
    (hA : ∀ m ∈ K, ∀ v : Fin p → ℂ,
        c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L m)) *ᵥ v)).re)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian) :
    ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) ≤
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) *
        √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) := by
  have hg0 : 0 ≤ ∫ ω, |g ω| := integral_nonneg fun _ => abs_nonneg _
  have hb : 0 ≤ 1 + t := by linarith
  have hcoef : 0 ≤ p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) := by
    have := P.qKapS_nonneg (r := r) (N := N) hh hCχ ht
    have := Real.rpow_nonneg hb (-M')
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sum_abs_eig_le K hBm) hcoef)
  have := sum_err_le K (fun m i => (hBm m).eigenvalues i) (fun m i => P.qErrS h r N Cχ t
      (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
        ∫ ω, |g ω|) (κ := p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|))
      (X := (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η))
      (fun m hm i => mul_le_mul_of_nonneg_right
        (P.qErrS_eigvec_le (r := r) (N := N) hh hc hCχ ht _ (hS m hm) (hA m hm) (hBm m) i) hg0)
  exact this

theorem taperCols_info_ge_main_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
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
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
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
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) ≤
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re →
      ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re -
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|)) ^ 2 /
        (P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t ^ 2 *
          ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, hA⟩ := P.taperCols_num_main_sep hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := hA η hη
  obtain ⟨ρ₂, hρ₂⟩ := P.taperCols_info_ge_sharp'_sep hf hii hfm hfi hfe hχ hne a hL hsupp hB hr hrN hc hN hg hCχ hF η hη
  refine ⟨max ρ₁ ρ₂, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 hErr => ?_⟩
  have hT' : ((blkSym K e Bm) * (blkSym K e Bm)).trace.re = ∑ m ∈ K, (Bm m * Bm m).trace.re := by
    rw [trace_blkSym_sq, Complex.re_sum]
  have hI := hρ₂ hh hh1 hs hsa rr lam hcov hinj K ht hK (fun q m hm => (le_max_right _ _).trans (hKρ q m hm)) hc0 S hS
    hSc e hPD (GaussianLean.specCov_symm (μ := (volume : Measure E)) (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E)) (fun ω => g (WithLp.ofLp ω))) (blkSym_isHermitian K e hBm) (hT'.symm ▸ hT) hG0
  rw [hT'] at hI
  have hX := hρ₁ hh hh1 hs rr lam hcov hinj L K S e Bm hBm ht hK
    (fun m hm q => by
      have := (le_max_left _ _).trans (hKρ q m hm)
      simpa only [PerPattern.als, WithLp.toLp_add, WithLp.toLp_ofLp] using this) hS
  have hmain : ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re =
      ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    Finset.sum_congr rfl fun m hm => by rw [hBmK m hm]
  rw [hmain] at hX
  exact sq_div_le_of_abs_sub_le (by simpa only [mul_assoc] using hX) (by simpa only [mul_assoc] using hErr)
    hT.le hI

theorem taperCols_info_ge_rel_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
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
      ∀ K : Finset (Fin d → ℤ), ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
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
      0 < P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t →
      ∀ {ε : ℝ}, ε ≤ 1 →
      (p / c * P.qKapS h r N Cχ t * (∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η)) *
        √(p * K.card * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
        ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) →
      (1 - ε) ^ 2 * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2)) ^ 2 *
          (∑ m ∈ K, (Bm m * Bm m).trace.re) /
        P.sharpGS h r N Cχ L B (∫ x, χ x ^ 2) η (∫ ω, |f ω|) K.card c t ^ 2 ≤
      ((GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω)) *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)))⁻¹ *
        GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).trace := by
  obtain ⟨C, hC0, H⟩ := P.taperCols_info_ge_main_sep hf hii hfm hfi hfe hgm hSg hgf hslow hgi hge hχ hne a hL hsupp hB hr
    hrN hc hN hg hCχ hF hFc hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := H η hη
  refine ⟨ρ, fun {h} hh hh1 hs hsa {n} rr lam hcov hinj K {t} ht hK hKρ {c} hc0 S hS hSc {M} e hPD Bm hBm hBmK
    hT hG0 {ε} hε hrel => ?_⟩
  have ha : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hErr := (P.numErr_le_sep (r := r) (N := N) (g := g) hh hc0 hCχ ht.le hC0 hη.le L K S hS hSc Bm hBm (M' := M')).trans hrel
  have hε0 : ε * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re) ≤
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT (cplx χ) ζ‖ ^ 2) * ∑ m ∈ K, (Bm m * Bm m).trace.re :=
    mul_le_of_le_one_left (mul_nonneg ha hT.le) hε
  exact (rel_err_le hErr hε ha hT).trans (hρ hh hh1 hs hsa rr lam hcov hinj K ht hK hKρ hc0 S hS hSc e hPD Bm hBm hBmK
    hT hG0 (hErr.trans hε0))

end MLEJets.Periodic.PerPattern
