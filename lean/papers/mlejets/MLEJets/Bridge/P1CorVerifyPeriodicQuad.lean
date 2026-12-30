import MLEJets.Bridge.P1CorVerifyPeriodic

/-!
# The quadratic form of the matrix spectral density of a periodic pattern

Paper: `supp/part1.tex`, proof of the information part of `thm:gdperiodic` (l.452-488) and of `prop:gdpattern`
(l.509-517). For `y ∈ ℂ^p`, with `w_q = (e^{iω_q·hx_r})_r` and `z_q = Σ_s y_s \bar w_{q,s}`,
`y^*G_h(ω)y = Σ_{q∈Λ^*} f(ω_q)|z_q|²` (`G_h(ω) = Σ_q f(ω_q)w_qw_q^*`). Consequences, all termwise in `q`:

* `quad_G`: the representation (for `f` summable over the aliases);
* `quad_G_re_nonneg`, `quad_G_im`: `G_h ⪰ 0` for `f ≥ 0`, and `y^*G_hy` is real for real `f`;
* **`quad_G_abs_le`**: if `|g(ω_q)| ≤ S f(ω_q)` for all `q`, then `|y^*G_h[g]y| ≤ S y^*G_h[f]y`. With `g = sf` this
  is `-sup_q|s(ω_q)|G_h ≤ M_h ≤ sup_q|s(ω_q)|G_h` (the excluded-frequency bound, l.480; the domination in
  `prop:gdpattern`, l.513);
* **`quad_G_mono`**: `g ≤ g'` on the aliases gives `G_h[g] ≤ G_h[g']`; with `g = (1-ε)f(·_k)`-type termwise bounds
  this is `(1-ε)G'_h(k) ≤ G'_h(ω) ≤ (1+ε)G'_h(k)` (l.466-467, the `w_q` do not depend on `ω` there);
* `G_conj`: `G_h` is Hermitian (`G_{sr} = \bar G_{rs}`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real Matrix Complex

variable {d p : ℕ}

namespace PerPattern

variable (P : PerPattern d p)

/-- The phase vector `w_q = (e^{iω_q·hx_r})_r` of the alias `ω_q`, `q = B^{-⊤}k`. -/
def wv (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) : Fin p → ℂ :=
  fun r => Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • P.x r) : ℝ) : ℂ))

/-- `z_q = Σ_s y_s \bar w_{q,s}`. -/
def zq (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) (y : Fin p → ℂ) : ℂ :=
  ∑ s, y s * (starRingEnd ℂ) (P.wv h ω k s)

lemma norm_wv (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) (r : Fin p) : ‖P.wv h ω k r‖ = 1 := by
  rw [wv, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma conj_exp_I (b : ℝ) : (starRingEnd ℂ) (Complex.exp (Complex.I * (b : ℂ))) = Complex.exp (-(Complex.I * b)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf

/-- `G_h(ω)_{rs} = Σ_q f(ω_q) w_{q,r}\bar w_{q,s}`. -/
lemma G_apply (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) (r s : Fin p) :
    P.G h f ω r s = ∑' k, (f (P.als h ω k) : ℂ) * (P.wv h ω k r * (starRingEnd ℂ) (P.wv h ω k s)) := by
  simp only [G, Matrix.of_apply]
  refine tsum_congr fun k => ?_
  congr 1
  simp only [wv, conj_exp_I, ← Complex.exp_add]
  congr 1
  rw [smul_sub, dotProduct_sub]; push_cast; ring

/-- `G_h` is Hermitian. -/
lemma G_conj (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) (r s : Fin p) :
    P.G h f ω s r = (starRingEnd ℂ) (P.G h f ω r s) := by
  rw [G_apply, G_apply, Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

lemma norm_zq_le (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) (y : Fin p → ℂ) : ‖P.zq h ω k y‖ ≤ ∑ s, ‖y s‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, Complex.norm_conj, norm_wv, mul_one]

lemma normSq_zq_le (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) (y : Fin p → ℂ) :
    Complex.normSq (P.zq h ω k y) ≤ (∑ s, ‖y s‖) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_zq_le h ω k y) 2

/-- Summability of `f(ω_q)|z_q|²` from that of `f(ω_q)`. -/
lemma summable_quad {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (y : Fin p → ℂ) : Summable fun k => f (P.als h ω k) * Complex.normSq (P.zq h ω k y) := by
  refine Summable.of_norm_bounded (hs.abs.mul_right ((∑ s, ‖y s‖) ^ 2)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (P.normSq_zq_le h ω k y) (abs_nonneg _)

/-- **The quadratic form of `G_h`**: `y^*G_h(ω)y = Σ_q f(ω_q)|z_q|²`. -/
theorem quad_G {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (y : Fin p → ℂ) :
    star y ⬝ᵥ (P.G h f ω *ᵥ y) = ((∑' k, f (P.als h ω k) * Complex.normSq (P.zq h ω k y) : ℝ) : ℂ) := by
  set F : (Fin d → ℤ) → ℝ := fun k => f (P.als h ω k)
  set w := P.wv h ω
  have hT : ∀ r s, Summable fun k => (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y s) := by
    intro r s
    refine Summable.of_norm_bounded (hs.abs.mul_right (‖y r‖ * ‖y s‖)) fun k => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, w, norm_wv, mul_one, one_mul]
    exact le_of_eq (by ring)
  have e1 : star y ⬝ᵥ (P.G h f ω *ᵥ y) = ∑ r, ∑ s, ∑' k,
      (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y s) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [G_apply, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  rw [e1, Complex.ofReal_tsum]
  have e2 : ∀ r, ∑ s, ∑' k, (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y s) =
      ∑' k, ∑ s, (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * y s) := fun r =>
    (Summable.tsum_finsetSum fun s _ => hT r s).symm
  simp only [e2]
  rw [← Summable.tsum_finsetSum fun r _ => summable_sum fun s _ => hT r s]
  · refine tsum_congr fun k => ?_
    have hz : (starRingEnd ℂ) (P.zq h ω k y) = ∑ r, (starRingEnd ℂ) (y r) * w k r := by
      simp only [zq, map_sum, map_mul, Complex.conj_conj, w]
    push_cast
    rw [← Complex.mul_conj, hz, mul_comm (P.zq h ω k y), zq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [w]; ring

/-- `y^*G_hy` is real for real `f`. -/
lemma quad_G_im {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (y : Fin p → ℂ) : (star y ⬝ᵥ (P.G h f ω *ᵥ y)).im = 0 := by
  rw [P.quad_G hs y, Complex.ofReal_im]

/-- **`G_h ⪰ 0`** for `f ≥ 0`. -/
lemma quad_G_re_nonneg {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (hf : ∀ k, 0 ≤ f (P.als h ω k)) (y : Fin p → ℂ) : 0 ≤ (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re := by
  rw [P.quad_G hs y, Complex.ofReal_re]
  exact tsum_nonneg fun k => mul_nonneg (hf k) (Complex.normSq_nonneg _)

/-- **Termwise monotonicity**: `g ≤ g'` on the aliases gives `G_h[g] ≤ G_h[g']` as Hermitian forms. -/
theorem quad_G_mono {h : ℝ} {g g' : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hg : Summable fun k => g (P.als h ω k))
    (hg' : Summable fun k => g' (P.als h ω k)) (hle : ∀ k, g (P.als h ω k) ≤ g' (P.als h ω k)) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (P.G h g ω *ᵥ y)).re ≤ (star y ⬝ᵥ (P.G h g' ω *ᵥ y)).re := by
  rw [P.quad_G hg y, P.quad_G hg' y, Complex.ofReal_re, Complex.ofReal_re]
  exact Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (hle k) (Complex.normSq_nonneg _))
    (P.summable_quad hg y) (P.summable_quad hg' y)

/-- **The excluded-frequency bound** (`supp/part1.tex` l.480; domination in `prop:gdpattern`): if
`|g(ω_q)| ≤ S f(ω_q)` for every alias, then `|y^*G_h[g](ω)y| ≤ S·y^*G_h[f](ω)y`. With `g = s f` this is
`-sup_q|s(ω_q)|G_h ≤ M_h ≤ sup_q|s(ω_q)|G_h`. -/
theorem quad_G_abs_le {h S : ℝ} {f g : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hf : Summable fun k => f (P.als h ω k))
    (hg : Summable fun k => g (P.als h ω k)) (hgf : ∀ k, |g (P.als h ω k)| ≤ S * f (P.als h ω k))
    (y : Fin p → ℂ) : ‖star y ⬝ᵥ (P.G h g ω *ᵥ y)‖ ≤ S * (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re := by
  rw [P.quad_G hg y, P.quad_G hf y, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, ← tsum_mul_left]
  have hSf : Summable fun k => S * (f (P.als h ω k) * Complex.normSq (P.zq h ω k y)) :=
    (P.summable_quad hf y).mul_left S
  have hgN := P.summable_quad hg y
  rw [abs_le]; constructor
  · rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun k => ?_) hSf.neg hgN
    have := (abs_le.1 (hgf k)).1
    have hN := Complex.normSq_nonneg (P.zq h ω k y)
    nlinarith
  · refine Summable.tsum_le_tsum (fun k => ?_) hgN hSf
    have := (abs_le.1 (hgf k)).2
    have hN := Complex.normSq_nonneg (P.zq h ω k y)
    nlinarith

/-! ### Lattice designs (`p = 1`) -/

/-- For `p = 1` (a lattice `hBℤ^d`, `sec:gdlattice`), `G_h` is the `1 × 1` matrix of the folding over the dual
lattice, `Σ_q f(ω_q)`. -/
lemma G_one (P : PerPattern d 1) (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    P.G h f ω = Matrix.of fun _ _ => ((∑' k, f (P.als h ω k) : ℝ) : ℂ) := by
  ext r s
  fin_cases r; fin_cases s
  simp only [G, Matrix.of_apply, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  simp

/-- **`Ĩ^per_h` for a lattice** (`p = 1`): `|D|/(2(2π)^d)∫_{C_{h,Λ}} s_{h,a}s_{h,b}`, `s_{h,a} = Σ_q∂_af(ω_q)/Σ_qf(ω_q)`,
the formula of `sec:gdlattice` (folding over the dual lattice, fundamental domain the Voronoi cell). -/
lemma Iper_one (P : PerPattern d 1) {q : ℕ} (vD h : ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (a b : Fin q) :
    P.Iper vD h f g a b = vD / (2 * (2 * π) ^ d) * ∫ ω in P.cell h,
      (∑' k, g a (P.als h ω k)) / (∑' k, f (P.als h ω k)) *
        ((∑' k, g b (P.als h ω k)) / (∑' k, f (P.als h ω k))) := by
  simp only [Iper, G_one, triv_trace]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

end PerPattern

end MLEJets.Periodic
