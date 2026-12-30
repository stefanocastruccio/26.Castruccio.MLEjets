import MLEJets.Bridge.P1CorVerifyPeriodicTaperGp

/-!
# `cor:verify`(b), periodic designs, part 20: the Gram quadratic form of the tapered vectors on a sublattice block

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466-470). For `y ∈ ℂ^p` the vector
`v_y = Σ_ry_ru_{k,r}` (the tapered vectors of the block `k`, all sublattices) has fibre `(y_sc_{k,s}(ω))_s`, so
`v_y^*Σ[f]v_y = ∫_C Re(φ^*G_hφ)`; replacing `c_{k,s}` by the `q = 0` aliases `m_{k,s}` costs `O(h^{N-r})`, and the
`q = 0` form is `A^{-2}|𝓕χ(k-ω)|²·y'^*G'_h(ω)y'` (`taperMain_quad`).

General (namespace `MLEJets.Periodic.PerPattern`):
* `nrm1 u = Σ_r‖u_r‖`; `aliasSum h f ω = Σ_q|f(ω_q)|`;
* `abs_bil_le`: `|Re(u^*Gv)| ≤ S·‖u‖₁‖v‖₁` when every `|G_{rs}| ≤ S`;
* **`integral_cell_aliasSum`**: `ω ↦ Σ_q|f(ω_q)|` is integrable on the cell, with integral `≤ ∫|f|`;
* **`cellForm_approx`**: if the fibres `φ_a, φ_b` of two complex coefficient vectors are within `e_a, e_b` (in `ℓ¹`) of
  measurable `ψ_a, ψ_b` with `‖ψ_a‖₁ ≤ M_a`, `‖ψ_b‖₁ ≤ M_b` on the cell, then
  `|Re(a^*Σ[f]b) - ∫_C Re(ψ_a^*G_hψ_b)| ≤ (e_a(M_b+e_b) + M_ae_b)∫|f|`.

Pattern-level:
* `taperVecY`: `v_y = Σ_ry_ru_{k,r}`; `taper_fibre_y`: its fibre is `(y_sc_{k,s})_s`;
* **`taperQuad_approx`**: `|Re(v_y^*Σ[f]v_y) - ∫_C A^{-2}|𝓕χ(-(ω-k))|²Re(y'^*G'_h(ω)y')| ≤ ‖y‖₁²e(2m+e)∫|f|`,
  `y' = D(k)^*y`, `m = A^{-1}C_χ`, `e = A^{-1}C_χ(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`.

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

/-- The `ℓ¹` norm `Σ_r‖u_r‖`. -/
def nrm1 (u : Fin p → ℂ) : ℝ := ∑ r, ‖u r‖

lemma nrm1_nonneg (u : Fin p → ℂ) : 0 ≤ nrm1 u := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma nrm1_add_le (u v : Fin p → ℂ) : nrm1 (u + v) ≤ nrm1 u + nrm1 v := by
  unfold nrm1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => norm_add_le _ _

/-- `|Re(u^*Gv)| ≤ S·‖u‖₁‖v‖₁` when every `|G_{rs}| ≤ S`. -/
lemma abs_bil_le {G : Matrix (Fin p) (Fin p) ℂ} {S : ℝ} (hG : ∀ r s, ‖G r s‖ ≤ S) (u v : Fin p → ℂ) :
    |bil G u v| ≤ S * (nrm1 u * nrm1 v) := by
  unfold bil nrm1
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_mul, Complex.norm_conj, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [norm_mul]
  have := hG r s
  have h1 := norm_nonneg (u r); have h2 := norm_nonneg (v s)
  calc ‖u r‖ * (‖G r s‖ * ‖v s‖) ≤ ‖u r‖ * (S * ‖v s‖) := by gcongr
    _ = _ := by ring

lemma bil_sub_sub (G : Matrix (Fin p) (Fin p) ℂ) (u u' v v' : Fin p → ℂ) :
    bil G u v - bil G u' v' = bil G (u - u') v + bil G u' (v - v') := by
  unfold bil
  rw [← Complex.sub_re, ← Complex.add_re]
  congr 1
  simp only [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
  ring

/-- `Σ_q|f(ω_q)|`. -/
def aliasSum (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : ℝ := ∑' q, |f (P.als h ω q)|

lemma measurable_aliasSum (h : ℝ) {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) : Measurable (P.aliasSum h f) := by
  unfold aliasSum
  refine Measurable.tsum fun q => ?_
  have hals : Continuous fun ω : Fin d → ℝ => P.als h ω q := continuous_id.add continuous_const
  exact (hfm.comp hals.measurable).abs

/-- **`ω ↦ Σ_q|f(ω_q)|` is integrable on the cell, with integral at most `∫|f|`.** -/
theorem integral_cell_aliasSum {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f)
    (hf : Integrable f) (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) :
    IntegrableOn (P.aliasSum h f) (P.cell h) ∧ ∫ ω in P.cell h, P.aliasSum h f ω ≤ ∫ ω, |f ω| := by
  have hm := P.measurable_aliasSum h hfm
  have hnn : ∀ ω, 0 ≤ P.aliasSum h f ω := fun ω => tsum_nonneg fun _ => abs_nonneg _
  have hint : IntegrableOn (P.aliasSum h f) (P.cell h) :=
    P.integrableOn_cell_of_le hh hm.aestronglyMeasurable hf hs fun ω _ => by
      rw [abs_of_nonneg (hnn ω)]; rfl
  refine ⟨hint, ?_⟩
  have hvor := GaussianLean.Voronoi.lintegral_eq_vor (P.cellA h) (P.cellA_det hh) hf.1.eNorm
  rw [← P.cell_eq_vor] at hvor
  simp only [← P.als_eq_lv] at hvor
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hm.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _) hf.1.norm]
  refine ENNReal.toReal_mono ?_ ?_
  · have := hf.2
    simpa [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using this.ne
  calc ∫⁻ ω in P.cell h, ENNReal.ofReal (P.aliasSum h f ω)
      = ∫⁻ ω in P.cell h, ∑' k, ‖f (P.als h ω k)‖ₑ := by
        refine lintegral_congr fun ω => ?_
        rw [aliasSum, ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hs ω)]
        simp only [← Real.norm_eq_abs, ofReal_norm]
    _ = ∫⁻ ω, ‖f ω‖ₑ := hvor.symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal |f ω| := by simp only [← Real.norm_eq_abs, ofReal_norm]; exact le_rfl

/-- **The cell form of two coefficient vectors, approximated**: if on the cell the fibres `φ_a, φ_b` are within
`e_a, e_b` (in `ℓ¹`) of measurable `ψ_a, ψ_b` with `‖ψ_a‖₁ ≤ M_a`, `‖ψ_b‖₁ ≤ M_b`, then
`|Re(a^*Σ[f]b) - ∫_C Re(ψ_a^*G_hψ_b)| ≤ (e_a(M_b+e_b) + M_ae_b)∫|f|`. -/
theorem cellForm_approx {h : ℝ} (hh : h ≠ 0) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) (a b : Fin n → ℂ)
    {ψa ψb : (Fin d → ℝ) → Fin p → ℂ} (hψa : Measurable ψa) (hψb : Measurable ψb) {ea eb Ma Mb : ℝ}
    (hea : ∀ ω ∈ P.cell h, nrm1 (∑ j, a j • P.cf h (r j) (lam j) ω - ψa ω) ≤ ea)
    (heb : ∀ ω ∈ P.cell h, nrm1 (∑ j, b j • P.cf h (r j) (lam j) ω - ψb ω) ≤ eb)
    (hMa : ∀ ω ∈ P.cell h, nrm1 (ψa ω) ≤ Ma) (hMb : ∀ ω ∈ P.cell h, nrm1 (ψb ω) ≤ Mb)
    (hMa0 : 0 ≤ Ma) (hMb0 : 0 ≤ Mb) (hea0 : 0 ≤ ea) (heb0 : 0 ≤ eb) :
    |(∑ j, ∑ k, (starRingEnd ℂ) (a j) * b k *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j k : ℂ)).re - ∫ ω in P.cell h, bil (P.G h f ω) (ψa ω) (ψb ω)| ≤
      (ea * (Mb + eb) + Ma * eb) * ∫ ω, |f ω| := by
  rw [P.complexGram_cell' hh r lam hfm hfi hfe hs a b]
  obtain ⟨hSi, hSle⟩ := P.integral_cell_aliasSum hh hfm hfi hs
  have hGm := P.measurable_G h hfm
  set φa : (Fin d → ℝ) → Fin p → ℂ := fun ω => ∑ j, a j • P.cf h (r j) (lam j) ω
  set φb : (Fin d → ℝ) → Fin p → ℂ := fun ω => ∑ j, b j • P.cf h (r j) (lam j) ω
  have hφa : Measurable φa := Finset.measurable_sum _ fun j _ =>
    show Measurable fun ω => a j • P.cf h (r j) (lam j) ω from (P.measurable_cf h (r j) (lam j)).const_smul (a j)
  have hφb : Measurable φb := Finset.measurable_sum _ fun j _ =>
    show Measurable fun ω => b j • P.cf h (r j) (lam j) ω from (P.measurable_cf h (r j) (lam j)).const_smul (b j)
  have hGS : ∀ ω r s, ‖P.G h f ω r s‖ ≤ P.aliasSum h f ω := fun ω r s => P.norm_G_entry_le (hs ω) r s
  have hS0 : ∀ ω, 0 ≤ P.aliasSum h f ω := fun ω => tsum_nonneg fun _ => abs_nonneg _
  have hφaM : ∀ ω ∈ P.cell h, nrm1 (φa ω) ≤ Ma + ea := fun ω hω => by
    have := nrm1_add_le (ψa ω) (φa ω - ψa ω)
    rw [add_sub_cancel] at this
    linarith [hMa ω hω, hea ω hω]
  have hφbM : ∀ ω ∈ P.cell h, nrm1 (φb ω) ≤ Mb + eb := fun ω hω => by
    have := nrm1_add_le (ψb ω) (φb ω - ψb ω)
    rw [add_sub_cancel] at this
    linarith [hMb ω hω, heb ω hω]
  set K := ea * (Mb + eb) + Ma * eb
  have hK : 0 ≤ K := by positivity
  have hA : ∀ ω ∈ P.cell h, ‖bil (P.G h f ω) (φa ω) (φb ω)‖ ≤ ((Ma + ea) * (Mb + eb)) * P.aliasSum h f ω := by
    intro ω hω
    rw [Real.norm_eq_abs, mul_comm]
    refine (abs_bil_le (hGS ω) _ _).trans (mul_le_mul_of_nonneg_left ?_ (hS0 ω))
    exact mul_le_mul (hφaM ω hω) (hφbM ω hω) (nrm1_nonneg _) (by linarith)
  have hB : ∀ ω ∈ P.cell h, ‖bil (P.G h f ω) (ψa ω) (ψb ω)‖ ≤ (Ma * Mb) * P.aliasSum h f ω := by
    intro ω hω
    rw [Real.norm_eq_abs, mul_comm]
    refine (abs_bil_le (hGS ω) _ _).trans (mul_le_mul_of_nonneg_left ?_ (hS0 ω))
    exact mul_le_mul (hMa ω hω) (hMb ω hω) (nrm1_nonneg _) hMa0
  have hAi : IntegrableOn (fun ω => bil (P.G h f ω) (φa ω) (φb ω)) (P.cell h) :=
    Integrable.mono' (hSi.const_mul _) (measurable_bil hGm hφa hφb).aestronglyMeasurable
      ((ae_restrict_iff' (P.cell_measurable h)).2 (Filter.Eventually.of_forall hA))
  have hBi : IntegrableOn (fun ω => bil (P.G h f ω) (ψa ω) (ψb ω)) (P.cell h) :=
    Integrable.mono' (hSi.const_mul _) (measurable_bil hGm hψa hψb).aestronglyMeasurable
      ((ae_restrict_iff' (P.cell_measurable h)).2 (Filter.Eventually.of_forall hB))
  rw [← integral_sub hAi hBi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hSi.const_mul K)
    ((ae_restrict_iff' (P.cell_measurable h)).2 (Filter.Eventually.of_forall fun ω hω => ?_))).trans ?_
  · rw [Real.norm_eq_abs, bil_sub_sub]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_bil_le (hGS ω) (φa ω - ψa ω) (φb ω)
    have h2 := abs_bil_le (hGS ω) (ψa ω) (φb ω - ψb ω)
    have h3 : nrm1 (φa ω - ψa ω) * nrm1 (φb ω) ≤ ea * (Mb + eb) :=
      mul_le_mul (hea ω hω) (hφbM ω hω) (nrm1_nonneg _) hea0
    have h4 : nrm1 (ψa ω) * nrm1 (φb ω - ψb ω) ≤ Ma * eb :=
      mul_le_mul (hMa ω hω) (heb ω hω) (nrm1_nonneg _) hMa0
    have hS := hS0 ω
    have h5 := mul_le_mul_of_nonneg_left h3 hS
    have h6 := mul_le_mul_of_nonneg_left h4 hS
    simp only [K]
    nlinarith
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hSle hK

/-- `v_y = Σ_ry_ru_{k,r}`: the combination of the tapered vectors of block `k` over the sublattices. -/
def taperVecY (h : ℝ) (χ : E → ℂ) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (y : Fin p → ℂ) (j : Fin n) : ℂ :=
  ∑ r, y r * P.taperVec h χ r k rr lam j

/-- The fibre of `v_y` is `(y_sc_{k,s}(ω))_s`. -/
theorem taper_fibre_y (h : ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (χ : E → ℂ)
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) (k : Fin d → ℝ) (y : Fin p → ℂ) (ω : Fin d → ℝ) :
    ∑ j, P.taperVecY h χ k rr lam y j • P.cf h (rr j) (lam j) ω = fun s => y s * P.taperCoef h χ s k ω := by
  classical
  have e : ∑ j, P.taperVecY h χ k rr lam y j • P.cf h (rr j) (lam j) ω =
      ∑ r, y r • ∑ j, P.taperVec h χ r k rr lam j • P.cf h (rr j) (lam j) ω := by
    simp only [taperVecY, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [e]
  simp only [fun r => P.taper_fibre_eq h rr lam r χ (hcov r) (fun i j hi hj hl => hinj i j (hi.trans hj.symm) hl) k ω]
  funext s
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The Gram quadratic form of block `k`, reduced to the `q = 0` form**: for `y ∈ ℂ^p`, on a design covering every
point of each sublattice in the support of `χ` once, `|k| ≤ c₀/h`, `0 < h ≤ 1`, `d < r ≤ N`,
`|Re(v_y^*Σ[f]v_y) - ∫_C A^{-2}|𝓕χ(-(ω-k))|²Re(y'^*G'_h(ω)y')| ≤ (‖y‖₁e(2‖y‖₁m + ‖y‖₁e) + ‖y‖₁m‖y‖₁e)∫|f|`, with
`y' = D(k)^*y`, `m = A^{-1}C_χ`, `e` the bound of `taperCoef_sub_main_le`. -/
theorem taperQuad_approx {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) (y : Fin p → ℂ) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (P.taperVecY h χ k rr lam y j) * P.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re -
      ∫ ω in P.cell h, (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re| ≤
      (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
    (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set m := (h ^ d * |P.B.det|)⁻¹ * Cχ
  have hN0 : 0 ≤ N := (Nat.cast_nonneg d).trans hN.le
  have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have hm : 0 ≤ m := by positivity
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
    positivity
  have hy := nrm1_nonneg y
  set ψ : (Fin d → ℝ) → Fin p → ℂ := fun ω s => y s * P.taperMain h χ s k ω
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun s => Continuous.measurable ?_
    refine continuous_const.mul ?_
    unfold taperMain
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · refine Complex.continuous_exp.comp (Continuous.neg (Continuous.mul ?_ continuous_const))
      refine Complex.continuous_ofReal.comp (continuous_const.inner ?_)
      exact (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const) |>.neg
    · exact hFc.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)).neg
  have hfib := P.taper_fibre_y h rr lam χ hcov hinj k y
  have he' : ∀ ω ∈ P.cell h, nrm1 (∑ j, P.taperVecY h χ k rr lam y j • P.cf h (rr j) (lam j) ω - ψ ω) ≤
      nrm1 y * e := by
    intro ω hω
    rw [hfib]
    unfold nrm1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [ψ, Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (P.taperCoef_sub_main_le hh hh1 hr hrN s hc hN hg hCχ hF hω hk) (norm_nonneg _)
  have hM : ∀ ω ∈ P.cell h, nrm1 (ψ ω) ≤ nrm1 y * m := by
    intro ω _
    unfold nrm1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [ψ, norm_mul]
    exact mul_le_mul_of_nonneg_left (P.norm_taperMain_le hh s hCχ hF hN0 k ω) (norm_nonneg _)
  have h0 := P.cellForm_approx hh.ne' rr lam hfm hfi hfe hs (P.taperVecY h χ k rr lam y)
    (P.taperVecY h χ k rr lam y) hψ hψ he' he' hM hM (by positivity) (by positivity) (by positivity)
    (by positivity)
  have hbil : ∀ ω, bil (P.G h f ω) (ψ ω) (ψ ω) = (h ^ d * |P.B.det|)⁻¹ ^ 2 *
      ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re := by
    intro ω
    rw [← Complex.re_ofReal_mul, ← P.taperMain_quad h f χ k ω y]
    unfold bil
    congr 1
    simp only [ψ, dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [hbil] at h0
  convert h0 using 2

end MLEJets.Periodic.PerPattern
