import MLEJets.Bridge.P1CorVerifyPeriodicTaperAlias
import MLEJets.Bridge.P1CorVerifyPeriodicTaperGram

/-!
# `cor:verify`(b), periodic designs, part 18: the Gram matrix of the tapered vectors on the cell

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-469): "by Poisson summation over `hΛ`, the
Gram matrix of `{u_{k,r}}_r` is asymptotically proportional to `G'_h(k)`". This file reduces the Gram entries to cell
integrals of the fibre coefficients and replaces each coefficient by its `q = 0` alias.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* `taperVec h χ r₀ k`: the tapered coefficient vector `a_j = χ(t_j)e^{ik·hBλ_j}1[r_j = r₀]`;
* `taperCoef h χ r₀ k ω = Σ_λχ(t_λ)e^{-i⟨ω-k,hBλ⟩}`: its fibre coefficient;
* `taperMain h χ r₀ k ω = (h^d|det B|)^{-1}e^{…}𝓕χ(-(ω-k))`: the `q = 0` alias of the fibre coefficient;
* `taper_fibre_eq`: `Σ_ja_jc_j(ω) = taperCoef·e_{r₀}` (the first half of `taper_fibre`, without decay hypotheses);
* **`taperGram_cell`**: `Re(a_{k,r}^*Σ[f]a_{l,s}) = ∫_{C_{h,Λ}}Re(\bar c_{k,r}G_{h,rs}c_{l,s})`;
* **`taperCoef_sub_main_le`**: `|taperCoef - taperMain| ≤ (h^d|det B|)^{-1}·tail` (from `taper_fibre_approx`);
* `norm_taperMain_le`: `|taperMain| ≤ (h^d|det B|)^{-1}C_χ`;
* `re_prod_sub_le`: `|Re(\bar xgy) - Re(\bar x'gy')| ≤ |g|(|x-x'||y| + |x'||y-y'|)`;
* **`taperGram_integrand_le`**: the integrand of `taperGram_cell` differs from its `q = 0` version by at most
  `|G_{rs}|·e(2C_χ + e)`, `e = (h^d|det B|)^{-1}·tail`, on the cell for `|k|,|l| ≤ c₀/h`.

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

/-- The tapered coefficient vector `a_j = χ(t_j)e^{ik·hBλ_j}` on sublattice `r₀`, `0` elsewhere. -/
def taperVec (h : ℝ) (χ : E → ℂ) (r₀ : Fin p) (k : Fin d → ℝ) {n : ℕ} (r : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) (j : Fin n) : ℂ :=
  if r j = r₀ then χ (WithLp.toLp 2 (P.tpt h (r j) (lam j))) *
    Complex.exp (Complex.I * ((k ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec (lam j))) : ℝ) : ℂ)) else 0

/-- The fibre coefficient `Σ_λχ(t_λ)e^{-i⟨ω-k,hBλ⟩}` of the tapered vector. -/
def taperCoef (h : ℝ) (χ : E → ℂ) (r₀ : Fin p) (k ω : Fin d → ℝ) : ℂ :=
  ∑' l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
    Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E), WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) *
      Complex.I))

/-- The `q = 0` alias `(h^d|det B|)^{-1}e^{-i⟨hx_{r₀},-(ω-k)⟩}𝓕χ(-(ω-k))` of the fibre coefficient. -/
def taperMain (h : ℝ) (χ : E → ℂ) (r₀ : Fin p) (k ω : Fin d → ℝ) : ℂ :=
  ((h ^ d * |P.B.det| : ℝ) : ℂ)⁻¹ *
    (Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) * Complex.I)) *
      angFT χ (-WithLp.toLp 2 (ω - k)))

/-- The fibre of the tapered vector is `taperCoef·e_{r₀}`. -/
theorem taper_fibre_eq (h : ℝ) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (r₀ : Fin p) (χ : E → ℂ)
    (hcov : ∀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, r j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, r i = r₀ → r j = r₀ → lam i = lam j → i = j) (k ω : Fin d → ℝ) :
    ∑ j, P.taperVec h χ r₀ k r lam j • P.cf h (r j) (lam j) ω = Pi.single r₀ (P.taperCoef h χ r₀ k ω) := by
  classical
  unfold taperVec
  rw [P.sum_cf_sublattice h r lam r₀ _ (fun j hj => ite_eq_right hj) ω]
  congr 1
  set F : (Fin d → ℤ) → ℂ := fun l => χ (WithLp.toLp 2 (P.tpt h r₀ l)) *
    Complex.exp (-(((⟪(WithLp.toLp 2 (ω - k) : E), WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec l))⟫ : ℝ) : ℂ) *
      Complex.I))
  have hcov' : ∀ l, F l ≠ 0 → ∃ j, r j = r₀ ∧ lam j = l := fun l hl =>
    hcov l (left_ne_zero_of_mul hl)
  unfold taperCoef
  rw [← sum_design_eq_tsum r lam r₀ F hcov' hinj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : r j = r₀
  · rw [ite_eq_left hj, ite_eq_left hj, hj]
    simp only [F, mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    rw [inner_toLp_dot, sub_dotProduct]
    push_cast; ring
  · rw [ite_eq_right hj, ite_eq_right hj, zero_mul]

/-- **The Gram entries of the tapered vectors on the cell**: for even measurable `f ∈ L¹` with summable aliases,
`Re(a_{k,r₀}^*Σ[f]a_{l,s₀}) = ∫_{C_{h,Λ}}Re(\bar c_{k,r₀}(ω)G_h(ω)_{r₀s₀}c_{l,s₀}(ω))`. -/
theorem taperGram_cell {h : ℝ} (hh : h ≠ 0) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) (χ : E → ℂ) (r₀ s₀ : Fin p)
    (hcovr : ∀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, r j = r₀ ∧ lam j = l)
    (hinjr : ∀ i j, r i = r₀ → r j = r₀ → lam i = lam j → i = j)
    (hcovs : ∀ l, χ (WithLp.toLp 2 (P.tpt h s₀ l)) ≠ 0 → ∃ j, r j = s₀ ∧ lam j = l)
    (hinjs : ∀ i j, r i = s₀ → r j = s₀ → lam i = lam j → i = j) (k l : Fin d → ℝ) :
    (∑ j, ∑ j', (starRingEnd ℂ) (P.taperVec h χ r₀ k r lam j) * P.taperVec h χ s₀ l r lam j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re =
      ∫ ω in P.cell h, ((starRingEnd ℂ) (P.taperCoef h χ r₀ k ω) * P.G h f ω r₀ s₀ *
        P.taperCoef h χ s₀ l ω).re := by
  rw [P.complexGram_cell' hh r lam hfm hfi hfe hs]
  congr 1; funext ω
  rw [P.taper_fibre_eq h r lam r₀ χ hcovr hinjr, P.taper_fibre_eq h r lam s₀ χ hcovs hinjs, bil, form_single]

/-- **The fibre coefficient is its `q = 0` alias up to `O(h^{N-r})`**. -/
theorem taperCoef_sub_main_le {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    (r₀ : Fin p) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N) (hg : Decay χ N)
    (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    {ω k : Fin d → ℝ} (hω : ω ∈ P.cell h) (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) :
    ‖P.taperCoef h χ r₀ k ω - P.taperMain h χ r₀ k ω‖ ≤
      (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) := by
  have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have hAc : ((h ^ d * |P.B.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
  have h0 := P.taper_fibre_approx hh hh1 hr hrN r₀ hc hN hg hCχ hF hω hk
  have e : P.taperCoef h χ r₀ k ω - P.taperMain h χ r₀ k ω = ((h ^ d * |P.B.det| : ℝ) : ℂ)⁻¹ *
      (((h ^ d * |P.B.det| : ℝ) : ℂ) * P.taperCoef h χ r₀ k ω -
        Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) * Complex.I)) *
          angFT χ (-WithLp.toLp 2 (ω - k))) := by
    unfold taperMain; field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  exact mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hA.le)

/-- `|taperMain| ≤ (h^d|det B|)^{-1}C_χ`. -/
lemma norm_taperMain_le {h Cχ N : ℝ} (hh : 0 < h) (r₀ : Fin p) {χ : E → ℂ} (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) (hN : 0 ≤ N) (k ω : Fin d → ℝ) :
    ‖P.taperMain h χ r₀ k ω‖ ≤ (h ^ d * |P.B.det|)⁻¹ * Cχ := by
  have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  unfold taperMain
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hu : ‖Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r₀) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) *
      Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul]
  refine mul_le_mul_of_nonneg_left ((hF _).trans ?_) (inv_nonneg.2 hA.le)
  have h1 : (1 + ‖-WithLp.toLp 2 (ω - k)‖ : ℝ) ^ (-N) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (-WithLp.toLp 2 (ω - k) : E)]) (by linarith)
  nlinarith

/-- `|Re(\bar xgy) - Re(\bar x'gy')| ≤ |g|(|x-x'||y| + |x'||y-y'|)`. -/
lemma re_prod_sub_le (x x' g y y' : ℂ) :
    |((starRingEnd ℂ) x * g * y).re - ((starRingEnd ℂ) x' * g * y').re| ≤
      ‖g‖ * (‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖) := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have e : (starRingEnd ℂ) x * g * y - (starRingEnd ℂ) x' * g * y' =
      g * ((starRingEnd ℂ) (x - x') * y + (starRingEnd ℂ) x' * (y - y')) := by
    simp only [map_sub]; ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]

/-- **The Gram integrand is its `q = 0` version up to `O(h^{N-r})`**: on the cell, for `|k|,|l| ≤ c₀/h`,
`|Re(\bar c_kG_{rs}c_l) - Re(\bar m_kG_{rs}m_l)| ≤ |G_{rs}|·e(2A⁻¹C_χ + e)`, with `m` the `q = 0` aliases (`taperMain`),
`A = h^d|det B|` and `e = A⁻¹·tail` the bound of `taperCoef_sub_main_le`. -/
theorem taperGram_integrand_le {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    (r₀ s₀ : Fin p) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N) (hg : Decay χ N)
    (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N)) (g : ℂ)
    {ω k l : Fin d → ℝ} (hω : ω ∈ P.cell h) (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h)
    (hl : ‖(WithLp.toLp 2 l : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) :
    |((starRingEnd ℂ) (P.taperCoef h χ r₀ k ω) * g * P.taperCoef h χ s₀ l ω).re -
        ((starRingEnd ℂ) (P.taperMain h χ r₀ k ω) * g * P.taperMain h χ s₀ l ω).re| ≤
      ‖g‖ * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) *
        (2 * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) := by
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
    (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set m := (h ^ d * |P.B.det|)⁻¹ * Cχ
  have hN0 : 0 ≤ N := (Nat.cast_nonneg d).trans hN.le
  have h1 := P.taperCoef_sub_main_le hh hh1 hr hrN r₀ hc hN hg hCχ hF hω hk
  have h2 := P.taperCoef_sub_main_le hh hh1 hr hrN s₀ hc hN hg hCχ hF hω hl
  have h3 := P.norm_taperMain_le hh r₀ hCχ hF hN0 k ω
  have h4 := P.norm_taperMain_le hh s₀ hCχ hF hN0 l ω
  have h5 : ‖P.taperCoef h χ s₀ l ω‖ ≤ m + e := by
    have := norm_le_norm_add_norm_sub' (P.taperCoef h χ s₀ l ω) (P.taperMain h χ s₀ l ω)
    linarith
  have he : 0 ≤ e := (norm_nonneg _).trans h1
  have hm : 0 ≤ m := (norm_nonneg _).trans h3
  refine (re_prod_sub_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ‖P.taperCoef h χ r₀ k ω - P.taperMain h χ r₀ k ω‖ * ‖P.taperCoef h χ s₀ l ω‖ +
        ‖P.taperMain h χ r₀ k ω‖ * ‖P.taperCoef h χ s₀ l ω - P.taperMain h χ s₀ l ω‖
      ≤ e * (m + e) + m * e := by
        gcongr
    _ = e * (2 * m + e) := by ring

/-- `|G_h[f](ω)_{rs}| ≤ Σ_q|f(ω_q)|`. -/
lemma norm_G_entry_le {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => |f (P.als h ω k)|) (r s : Fin p) :
    ‖P.G h f ω r s‖ ≤ ∑' k, |f (P.als h ω k)| := by
  have hb : ∀ k, ‖(f (P.als h ω k) : ℂ) *
      Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ))‖ = |f (P.als h ω k)| := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [G, Matrix.of_apply]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simp only [hb]; exact hs
  · simp only [hb]

/-- **The entries of `G_h` are integrable on the cell, with `∫_C|G_{h,rs}| ≤ ∫|f|`** (the cell tiles `ℝ^d` under the
dual lattice). -/
theorem integral_cell_norm_G_le {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f)
    (hf : Integrable f) (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) (r s : Fin p) :
    IntegrableOn (fun ω => ‖P.G h f ω r s‖) (P.cell h) ∧ ∫ ω in P.cell h, ‖P.G h f ω r s‖ ≤ ∫ ω, |f ω| := by
  have hGm : Measurable fun ω => ‖P.G h f ω r s‖ :=
    ((P.measurable_G h hfm).eval.eval).norm
  have hle : ∀ ω, |‖P.G h f ω r s‖| ≤ ∑' k, |f (P.als h ω k)| := fun ω => by
    rw [abs_norm]; exact P.norm_G_entry_le (hs ω) r s
  have hint : IntegrableOn (fun ω => ‖P.G h f ω r s‖) (P.cell h) :=
    P.integrableOn_cell_of_le hh hGm.aestronglyMeasurable hf hs fun ω _ => hle ω
  refine ⟨hint, ?_⟩
  have hvor := GaussianLean.Voronoi.lintegral_eq_vor (P.cellA h) (P.cellA_det hh) hf.1.eNorm
  rw [← P.cell_eq_vor] at hvor
  simp only [← P.als_eq_lv] at hvor
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hGm.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hf.1.norm]
  refine ENNReal.toReal_mono ?_ ?_
  · have := hf.2
    simpa [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using this.ne
  calc ∫⁻ ω in P.cell h, ENNReal.ofReal ‖P.G h f ω r s‖
      ≤ ∫⁻ ω in P.cell h, ∑' k, ‖f (P.als h ω k)‖ₑ := by
        refine lintegral_mono fun ω => ?_
        calc ENNReal.ofReal ‖P.G h f ω r s‖ ≤ ENNReal.ofReal (∑' k, |f (P.als h ω k)|) :=
              ENNReal.ofReal_le_ofReal (P.norm_G_entry_le (hs ω) r s)
          _ = ∑' k, ENNReal.ofReal |f (P.als h ω k)| :=
              ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hs ω)
          _ = _ := by simp only [← Real.norm_eq_abs, ofReal_norm]
    _ = ∫⁻ ω, ‖f ω‖ₑ := hvor.symm
    _ = ∫⁻ ω, ENNReal.ofReal |f ω| := by simp only [← Real.norm_eq_abs, ofReal_norm]

set_option maxHeartbeats 400000 in
/-- **The Gram entries of the tapered vectors are the `q = 0` cell integrals up to `O(h^{N-r})`**: under the
hypotheses of `taperGram_cell` and `taper_fibre_approx`, for `|k|,|l| ≤ c₀/h`, `0 < h ≤ 1`,
`|Re(a_{k,r₀}^*Σ[f]a_{l,s₀}) - ∫_C Re(\bar m_{k,r₀}G_{h,r₀s₀}m_{l,s₀})| ≤ e(2A⁻¹C_χ + e)∫|f|`, with `m` the `q = 0`
aliases (`taperMain`), `A = h^d|det B|`, `e = A⁻¹C_χ(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
theorem taperGram_approx {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (r₀ s₀ : Fin p)
    (hcovr : ∀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinjr : ∀ i j, rr i = r₀ → rr j = r₀ → lam i = lam j → i = j)
    (hcovs : ∀ l, χ (WithLp.toLp 2 (P.tpt h s₀ l)) ≠ 0 → ∃ j, rr j = s₀ ∧ lam j = l)
    (hinjs : ∀ i j, rr i = s₀ → rr j = s₀ → lam i = lam j → i = j) {k l : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h)
    (hl : ‖(WithLp.toLp 2 l : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (P.taperVec h χ r₀ k rr lam j) * P.taperVec h χ s₀ l rr lam j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re -
      ∫ ω in P.cell h, ((starRingEnd ℂ) (P.taperMain h χ r₀ k ω) * P.G h f ω r₀ s₀ *
        P.taperMain h χ s₀ l ω).re| ≤
      ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) *
        (2 * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) * ∫ ω, |f ω| := by
  classical
  set K := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
        (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)) *
        (2 * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))
  rw [P.taperGram_cell hh.ne' rr lam hfm hfi hfe hs χ r₀ s₀ hcovr hinjr hcovs hinjs k l]
  obtain ⟨hGi, hGle⟩ := P.integral_cell_norm_G_le hh.ne' hfm hfi hs r₀ s₀
  have hGm : Measurable fun ω => P.G h f ω r₀ s₀ := (P.measurable_G h hfm).eval.eval
  -- measurability of the coefficients
  have hcm : ∀ (t : Fin p) (m : Fin d → ℝ) (hcov : ∀ l, χ (WithLp.toLp 2 (P.tpt h t l)) ≠ 0 →
      ∃ j, rr j = t ∧ lam j = l) (hinj : ∀ i j, rr i = t → rr j = t → lam i = lam j → i = j),
      Measurable fun ω => P.taperCoef h χ t m ω := by
    intro t m hcov hinj
    have e : (fun ω => P.taperCoef h χ t m ω) =
        fun ω => (∑ j, P.taperVec h χ t m rr lam j • P.cf h (rr j) (lam j) ω) t := by
      funext ω; rw [P.taper_fibre_eq h rr lam t χ hcov hinj]; simp
    rw [e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul
      ((P.measurable_cf h (rr j) (lam j)).eval)
  have hmm : ∀ (t : Fin p) (m : Fin d → ℝ), Measurable fun ω => P.taperMain h χ t m ω := by
    intro t m
    unfold taperMain
    refine Continuous.measurable ?_
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · refine Complex.continuous_exp.comp (Continuous.neg (Continuous.mul ?_ continuous_const))
      refine Complex.continuous_ofReal.comp (continuous_const.inner ?_)
      exact (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const) |>.neg
    · exact hFc.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)).neg
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
    (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set m := (h ^ d * |P.B.det|)⁻¹ * Cχ
  have hN0 : 0 ≤ N := (Nat.cast_nonneg d).trans hN.le
  have hm : 0 ≤ m := (norm_nonneg _).trans (P.norm_taperMain_le hh r₀ hCχ hF hN0 k 0)
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
    positivity
  -- pointwise bounds on the cell
  have hA : ∀ ω ∈ P.cell h, ‖((starRingEnd ℂ) (P.taperCoef h χ r₀ k ω) * P.G h f ω r₀ s₀ *
      P.taperCoef h χ s₀ l ω).re‖ ≤ (m + e) * (m + e) * ‖P.G h f ω r₀ s₀‖ := by
    intro ω hω
    have h1 : ‖P.taperCoef h χ r₀ k ω‖ ≤ m + e := by
      have := norm_le_norm_add_norm_sub' (P.taperCoef h χ r₀ k ω) (P.taperMain h χ r₀ k ω)
      linarith [P.taperCoef_sub_main_le hh hh1 hr hrN r₀ hc hN hg hCχ hF hω hk,
        P.norm_taperMain_le hh r₀ hCχ hF hN0 k ω]
    have h2 : ‖P.taperCoef h χ s₀ l ω‖ ≤ m + e := by
      have := norm_le_norm_add_norm_sub' (P.taperCoef h χ s₀ l ω) (P.taperMain h χ s₀ l ω)
      linarith [P.taperCoef_sub_main_le hh hh1 hr hrN s₀ hc hN hg hCχ hF hω hl,
        P.norm_taperMain_le hh s₀ hCχ hF hN0 l ω]
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := norm_nonneg (P.G h f ω r₀ s₀)
    calc ‖P.taperCoef h χ r₀ k ω‖ * ‖P.G h f ω r₀ s₀‖ * ‖P.taperCoef h χ s₀ l ω‖
        ≤ (m + e) * ‖P.G h f ω r₀ s₀‖ * (m + e) := by gcongr
      _ = _ := by ring
  have hB : ∀ ω, ‖((starRingEnd ℂ) (P.taperMain h χ r₀ k ω) * P.G h f ω r₀ s₀ *
      P.taperMain h χ s₀ l ω).re‖ ≤ m * m * ‖P.G h f ω r₀ s₀‖ := by
    intro ω
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := norm_nonneg (P.G h f ω r₀ s₀)
    have h1 := P.norm_taperMain_le hh r₀ hCχ hF hN0 k ω
    have h2 := P.norm_taperMain_le hh s₀ hCχ hF hN0 l ω
    calc ‖P.taperMain h χ r₀ k ω‖ * ‖P.G h f ω r₀ s₀‖ * ‖P.taperMain h χ s₀ l ω‖
        ≤ m * ‖P.G h f ω r₀ s₀‖ * m := by gcongr
      _ = _ := by ring
  have hAi : IntegrableOn (fun ω => ((starRingEnd ℂ) (P.taperCoef h χ r₀ k ω) * P.G h f ω r₀ s₀ *
      P.taperCoef h χ s₀ l ω).re) (P.cell h) := by
    refine Integrable.mono' (hGi.const_mul ((m + e) * (m + e))) ?_
      ((ae_restrict_iff' (P.cell_measurable h)).2 (Filter.Eventually.of_forall hA))
    exact (Complex.measurable_re.comp ((((Complex.continuous_conj.measurable.comp (hcm r₀ k hcovr hinjr))).mul hGm).mul
      (hcm s₀ l hcovs hinjs))).aestronglyMeasurable
  have hBi : IntegrableOn (fun ω => ((starRingEnd ℂ) (P.taperMain h χ r₀ k ω) * P.G h f ω r₀ s₀ *
      P.taperMain h χ s₀ l ω).re) (P.cell h) := by
    refine Integrable.mono' (hGi.const_mul (m * m)) ?_ (Filter.Eventually.of_forall hB)
    exact (Complex.measurable_re.comp (((Complex.continuous_conj.measurable.comp (hmm r₀ k)).mul hGm).mul (hmm s₀ l))).aestronglyMeasurable
  rw [← integral_sub hAi hBi, ← Real.norm_eq_abs]
  have hK : 0 ≤ K := by positivity
  refine (norm_integral_le_of_norm_le (hGi.const_mul K)
    ((ae_restrict_iff' (P.cell_measurable h)).2 (Filter.Eventually.of_forall fun ω hω => ?_))).trans ?_
  · rw [Real.norm_eq_abs, mul_comm K]
    exact P.taperGram_integrand_le hh hh1 hr hrN r₀ s₀ hc hN hg hCχ hF _ hω hk hl
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hGle hK

end MLEJets.Periodic.PerPattern
