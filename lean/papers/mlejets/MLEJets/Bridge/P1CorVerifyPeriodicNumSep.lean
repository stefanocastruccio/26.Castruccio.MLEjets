import MLEJets.Bridge.P1CorVerifyPeriodicTaperSharpSep

/-!
# `cor:verify`(b), periodic designs, part 45: the taper numerator with blocks in the shrunken cell

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-476). The numerator layer
(`TaperQuad`, `TaperOp`, `NumAsymp`, `NumMain`) used the ball `|k| ≤ c₀/h` twice: for the alias separation
`|(ω-k)_q| ≥ c₀/h` (`q ≠ 0`, `ω ∈ C_{h,Λ}`) and for `|ω − k| > c₀/h` off the cell. Both are packaged in
`KIn h t k` with a free constant `t > 0`; `c₀/h` is replaced by `t` in every error term.

* **`KIn`**; **`KIn_of_smul_cell`**: `k = ck'`, `k' ∈ C_{h,Λ}`, `0 ≤ c < 1` ⇒ `KIn h ((1−c)π/(h‖Bᵀ‖_F^{1/2})) k`
  (the shrunken cell); `KIn_of_ball`: the old ball hypothesis gives `KIn h (c₀/h) k`;
* `qErrS` (`qErr` with `t`), `qErr_eq_qErrS`;
* **`taperQuad_approx_sep`**, **`trace_blockX_approx_sep`**, **`cell_compl_le_sep`**, **`alias_cell_asymp_sep`**,
  **`cell_num_asymp_sep`**, **`trace_blockX_main_sep`**, **`trace_blockX_main_whiten_sep`**,
  **`taperCols_num_main_sep`**.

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

/-- **Admissible block frequency** `k` with constant `t`: every alias `q ≠ 0` of `ω − k` (`ω ∈ C_{h,Λ}`) has norm
`≥ t`, and every `ω ∉ C_{h,Λ}` is at distance `> t` from `k`. -/
def KIn (h t : ℝ) (k : Fin d → ℝ) : Prop :=
  (∀ ω ∈ P.cell h, ∀ q, q ≠ 0 → t ≤ ‖(WithLp.toLp 2 (P.als h (ω - k) q) : E)‖) ∧
    ∀ ω, ω ∉ P.cell h → t < ‖(WithLp.toLp 2 (ω - k) : E)‖

/-- **The shrunken cell is admissible**: `k = ck'` with `k' ∈ C_{h,Λ}`, `0 ≤ c < 1`, has constant
`t = (1−c)π/(h‖Bᵀ‖_F^{1/2})`. -/
theorem KIn_of_smul_cell {h c : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c) (hc1 : c < 1) {k' : Fin d → ℝ}
    (hk : k' ∈ P.cell h) : P.KIn h ((1 - c) * π / (h * √(frob P.Bᵀ))) (c • k') := by
  refine ⟨fun ω hω q hq => P.norm_als_sub_smul_ge' hh hc1.le hc0 hω hk hq, fun ω hω => ?_⟩
  by_contra hlt
  have hle := not_lt.1 hlt
  refine hω (P.mem_cell_of_smul_add hh hc0 hc1 hk ?_)
  calc ‖(WithLp.toLp 2 (ω - c • k') : E)‖ ≤ (1 - c) * π / (h * √(frob P.Bᵀ)) := hle
    _ = (1 - c) * (π / (h * √(frob P.Bᵀ))) := by ring

/-- The ball `|k| ≤ c₀/h` of the original layer is admissible with `t = c₀/h`. -/
theorem KIn_of_ball {h : ℝ} (hh : 0 < h) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) : P.KIn h (π / (2 * √(frob P.Bᵀ)) / h) k := by
  refine ⟨fun ω hω q hq => P.norm_als_sub_ge hh hω hk hq, fun ω hω => ?_⟩
  have hF0 := Real.sqrt_pos.2 (frob_pos P.Bᵀ)
  have h1 : ¬ (ω ⬝ᵥ ω ≤ (π / h) ^ 2 / frob P.Bᵀ) := fun hb => hω (P.ball_subset_cell hh hb)
  rw [not_le, ← norm_toLp_sq] at h1
  have h2 : π / h / √(frob P.Bᵀ) < ‖(WithLp.toLp 2 ω : E)‖ := by
    rw [div_lt_iff₀ hF0]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (frob_pos P.Bᵀ).le]
    rw [div_lt_iff₀ (frob_pos P.Bᵀ)] at h1
    linarith
  have h3 : ‖(WithLp.toLp 2 ω : E)‖ - ‖(WithLp.toLp 2 k : E)‖ ≤ ‖(WithLp.toLp 2 (ω - k) : E)‖ := by
    rw [WithLp.toLp_sub]; exact norm_sub_norm_le _ _
  have e : π / h / √(frob P.Bᵀ) - π / (2 * √(frob P.Bᵀ)) / h = π / (2 * √(frob P.Bᵀ)) / h := by
    field_simp; ring
  linarith

/-- `qErr` with the alias constant `t` in place of `c₀/h`. -/
def qErrS (h r N Cχ t : ℝ) (y : Fin p → ℂ) : ℝ :=
  nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * t ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
    (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
      (Cχ * t ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
    nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
      (Cχ * t ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))

lemma qErr_eq_qErrS (h r N Cχ : ℝ) (y : Fin p → ℂ) :
    P.qErr h r N Cχ y = P.qErrS h r N Cχ (π / (2 * √(frob P.Bᵀ)) / h) y := rfl

/-- **The Gram quadratic form of block `k`, reduced to the `q = 0` form**: for `y ∈ ℂ^p`, on a design covering every
point of each sublattice in the support of `χ` once, `|k| ≤ c₀/h`, `0 < h ≤ 1`, `d < r ≤ N`,
`|Re(v_y^*Σ[f]v_y) - ∫_C A^{-2}|𝓕χ(-(ω-k))|²Re(y'^*G'_h(ω)y')| ≤ (‖y‖₁e(2‖y‖₁m + ‖y‖₁e) + ‖y‖₁m‖y‖₁e)∫|f|`, with
`y' = D(k)^*y`, `m = A^{-1}C_χ`, `e` the bound of `taperCoef_sub_main_le`. -/
theorem taperQuad_approx_sep {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    {t : ℝ} (ht : 0 < t) (hk : P.KIn h t k) (y : Fin p → ℂ) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (P.taperVecY h χ k rr lam y j) * P.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re -
      ∫ ω in P.cell h, (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re| ≤
      (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (t) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (t) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (t) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  set e := (h ^ d * |P.B.det|)⁻¹ * (Cχ * (t) ^ (-(N - r)) *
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
      (P.taperCoef_sub_main_le_sep hh hh1 hr hrN s hc hN hg hCχ hF ht (hk.1 ω hω)) (norm_nonneg _)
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

/-- **The per-block numerator, reduced to the `q = 0` form** (l.474-476): for a Hermitian block symbol
`𝔅_k = Σ_iλ_iu_iu_i^*` and `y_i = D(k)Su_i`,
`|Re tr(𝔅_kX_k) - Σ_iλ_i∫_CA^{-2}|𝓕χ(-(ω-k))|²Re(y'_i^*G'_h[f](ω)y'_i)| ≤ Σ_i|λ_i|·qErr(y_i)∫|f|`,
generic in the (score-weighted) density `f` (for `f = s_vf₀` the hypotheses are those of `taperQuad_gv`). -/
theorem trace_blockX_approx_sep {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    {t : ℝ} (ht : 0 < t) (hk : P.KIn h t k) (S : Matrix (Fin p) (Fin p) ℂ)
    {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian) :
    |(Bk * P.blockX h f χ k rr lam S).trace.re - ∑ i, hB.eigenvalues i *
        ∫ ω in P.cell h, (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))) ⬝ᵥ
            (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ
              (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))))).re| ≤
      ∑ i, |hB.eigenvalues i| * (P.qErrS h r N Cχ t
        (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |f ω|) := by
  rw [P.trace_blockX h f χ k rr lam S hB, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Complex.re_ofReal_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (P.taperQuad_approx_sep hh hh1 hr hrN rr lam hfm hfi hfe hs hc hN hg hFc hCχ hF
    hcov hinj ht hk _) (abs_nonneg _)

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic.PerPattern

open MeasureTheory GaussianLean GaussianLean.Taper Matrix

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Cell versus `ℝ^d` for one alias term** (two-sided, for the numerator): for `|g| ≤ S_gf` and a rapidly
decaying `F`, there is `C` (independent of `h, k, v`) with
`|∫_{C_h}g(ω+v)|F(ω-k)|² - ∫_{ℝ^d}g(ω+v)|F(ω-k)|²| ≤ C(1 + c₀/h)^{-M'}f(k+v)` for `|k| ≤ c₀/h`,
`c₀ = π/(2√‖Bᵀ‖_F)`: outside the cell `|ω-k| > c₀/h` (`ball_subset_cell`). -/
theorem cell_compl_le_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω) {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F)
    (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → ∀ k v : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      Integrable (fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) ∧
      |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
          ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤
        C * (1 + t) ^ (-M') * f (k + v) := by
  obtain ⟨Ct, hCt0, hCt⟩ := hF.tail_le hc Mf M' hM'
  have hCf := hf.one_le_Cf
  refine ⟨Sg * Cf * Ct, by positivity, fun {h} hh k v {t} ht hk => ?_⟩
  set R := t
  have hR : 0 ≤ R := ht.le
  set Ψ : E → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hΨ : Integrable Ψ := hF.integrable_weight_sq hc Mf
  set Sx : Set E := {ζ | R < ‖ζ‖}
  have hSx : MeasurableSet Sx := measurableSet_lt measurable_const measurable_norm
  set Ψt : E → ℝ := Sx.indicator Ψ
  have hΨt : Integrable Ψt := hΨ.indicator hSx
  have hpi : ∀ φ : E → ℝ, Integrable φ → Integrable (fun ω : Fin d → ℝ => φ (WithLp.toLp 2 (ω - k))) ∧
      ∫ ω : Fin d → ℝ, φ (WithLp.toLp 2 (ω - k)) = ∫ x, φ x := fun φ hφ => by
    have h1 : Integrable (fun ω : Fin d → ℝ => φ (WithLp.toLp 2 ω)) :=
      ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding).2 hφ
    refine ⟨h1.comp_sub_right k, ?_⟩
    rw [integral_sub_right_eq_self (fun ω : Fin d → ℝ => φ (WithLp.toLp 2 ω)) k]
    exact (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding φ
  set K0 := Sg * Cf * f (k + v)
  have hK0 : 0 ≤ K0 := by
    have : 0 < f (k + v) := by simpa using hf.pos (WithLp.toLp 2 (k + v))
    positivity
  -- pointwise domination
  have hdom : ∀ ω, |g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤ K0 * Ψ (WithLp.toLp 2 (ω - k)) := by
    intro ω
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖F (WithLp.toLp 2 (ω - k))‖)]
    have h1 := hgf (ω + v)
    have h2 := hf.ratio (WithLp.toLp 2 (ω + v)) (WithLp.toLp 2 (k + v))
    have e : WithLp.toLp 2 (ω + v) - WithLp.toLp 2 (k + v) = (WithLp.toLp 2 (ω - k) : E) := by
      rw [← WithLp.toLp_sub]; congr 1; abel
    rw [e] at h2
    calc |g (ω + v)| * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 ≤ Sg * f (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ Sg * (Cf * (1 + ‖(WithLp.toLp 2 (ω - k) : E)‖) ^ Mf * f (k + v)) *
            ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hSg) (sq_nonneg _)
      _ = K0 * Ψ (WithLp.toLp 2 (ω - k)) := by simp only [K0, Ψ]; ring
  have hGm : Measurable fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 :=
    (hgm.comp (measurable_id.add_const v)).mul
      ((hc.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const))).norm.pow 2).measurable
  obtain ⟨hHi, -⟩ := hpi Ψ hΨ
  have hGi : Integrable (fun ω => g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
    (hHi.const_mul K0).mono' hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hdom ω)
  refine ⟨hGi, ?_⟩
  -- outside the cell, `|ω - k| > R`
  have hout : ∀ ω ∉ P.cell h, R < ‖(WithLp.toLp 2 (ω - k) : E)‖ := fun ω hω => hk.2 ω hω
  have hsplit := integral_add_compl (P.cell_measurable h) hGi
  obtain ⟨hTi, hTe⟩ := hpi Ψt hΨt
  have hb : |∫ ω in (P.cell h)ᶜ, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤
      Sg * Cf * Ct * (1 + R) ^ (-M') * f (k + v) := by
   calc |∫ ω in (P.cell h)ᶜ, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2|
      ≤ ∫ ω in (P.cell h)ᶜ, |g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ ω in (P.cell h)ᶜ, K0 * Ψt (WithLp.toLp 2 (ω - k)) := by
        refine setIntegral_mono_on hGi.abs.integrableOn (hTi.const_mul K0).integrableOn
          (P.cell_measurable h).compl fun ω hω => ?_
        have hmem : (WithLp.toLp 2 (ω - k) : E) ∈ Sx := hout ω hω
        simp only [Ψt, Set.indicator_of_mem hmem]
        exact hdom ω
    _ ≤ ∫ ω, K0 * Ψt (WithLp.toLp 2 (ω - k)) :=
        setIntegral_le_integral (hTi.const_mul K0) (Filter.Eventually.of_forall fun ω =>
          mul_nonneg hK0 (Set.indicator_nonneg (fun ζ _ => by
            have := Taper.one_add_norm_pos ζ; positivity) _))
    _ = K0 * ∫ x in Sx, Ψ x := by rw [integral_const_mul, hTe, integral_indicator hSx]
    _ ≤ K0 * (Ct * (1 + R) ^ (-M')) := mul_le_mul_of_nonneg_left (hCt R hR) hK0
    _ = Sg * Cf * Ct * (1 + R) ^ (-M') * f (k + v) := by simp only [K0]; ring
  have key : (∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
      ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 =
      -∫ ω in (P.cell h)ᶜ, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 := by
    linarith [hsplit]
  have hfin : |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
      ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2| ≤ Sg * Cf * Ct * (1 + R) ^ (-M') * f (k + v) := by
    rw [key, abs_neg]; exact hb
  exact hfin

/-- **One alias, two-sided** (main term of the numerator): `C` from the cell tail, `ρ` from `qform_asymp`. -/
theorem alias_cell_asymp_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → ∀ k v : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      ρ ≤ ‖(WithLp.toLp 2 (k + v) : E)‖ →
      |(∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - (∫ ζ, ‖F ζ‖ ^ 2) * g (k + v)| ≤
        (C * (1 + t) ^ (-M') + η) * f (k + v) := by
  obtain ⟨C, hC0, hC⟩ := P.cell_compl_le_sep hf hgm hSg hgf hF hc M' hM'
  have hgm' : Measurable fun x : E => g (WithLp.ofLp x) := hgm.comp (PiLp.continuous_ofLp 2 _).measurable
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := qform_asymp hf hgm' hSg (fun ω => hgf _) hslow hF hc η hη
  refine ⟨ρ, fun {h} hh k v {t} ht hk hkv => ?_⟩
  have H1 := (hC hh k v ht hk).2
  have H2 := hρ _ hkv
  rw [← integral_shift_eq_qnorm] at H2
  have e : (∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - (∫ ζ, ‖F ζ‖ ^ 2) * g (k + v) =
      ((∫ ω in P.cell h, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) -
        ∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) +
      ((∫ ω, g (ω + v) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - g (k + v) * ∫ ζ, ‖F ζ‖ ^ 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add H1 H2
  linarith

/-- **The numerator main term, summed over the aliases** (two-sided): with `w_q = |u_q(y)|²` and `k_q = k + v_q`,
`|∫_{C_h}|F(ω-k)|²Re(y^*G'_h[g](ω)y) - (∫|F|²)Re(y^*G'_h[g](k)y)| ≤ (C(1+c₀/h)^{-M'} + η)Re(y^*G'_h[f](k)y)`
for `|k| ≤ c₀/h` and all aliases `|k_q| ≥ ρ`; `C` independent of `η`, `ρ` independent of `h, k, y`. -/
theorem cell_num_asymp_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    {F : E → ℂ} (hF : Taper.RapidDecay F) (hc : Continuous F) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) → ∀ y : Fin p → ℂ,
      |(∫ ω in P.cell h, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re) -
          (∫ ζ, ‖F ζ‖ ^ 2) * (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re| ≤
        (C * (1 + t) ^ (-M') + η) * (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re := by
  obtain ⟨C, hC0, hA⟩ := P.alias_cell_asymp_sep hf hgm hSg hgf hslow hF hc M' hM'
  have hfm : Measurable f := hf.meas.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hfpos : ∀ ω, 0 < f ω := fun ω => by simpa using hf.pos (WithLp.toLp 2 ω)
  obtain ⟨_Cg, -, hCg⟩ := P.cell_compl_le_sep hf hgm hSg hgf hF hc M' hM'
  obtain ⟨_Cf, -, hCf⟩ := P.cell_compl_le_sep (g := f) hf hfm zero_le_one
    (fun ω => by rw [one_mul, abs_of_pos (hfpos ω)]) hF hc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh k {t} ht hk hkq hsf y => ?_⟩
  set R := t
  set W := ∫ ζ, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := Taper.one_add_norm_pos ζ; positivity
  set N := ∫ ζ, ‖F ζ‖ ^ 2
  set w : (Fin d → ℤ) → ℝ := fun q => Complex.normSq (P.uq q y)
  have hw : ∀ q, 0 ≤ w q := fun q => Complex.normSq_nonneg _
  set vq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => (2 * Real.pi / h) • P.dual q
  have hals : ∀ ω q, P.als h ω q = ω + vq q := fun _ _ => rfl
  have hsg : ∀ ω, Summable fun q => g (P.als h ω q) := fun ω =>
    Summable.of_norm_bounded ((hsf ω).mul_left Sg) fun q => by rw [Real.norm_eq_abs]; exact hgf _
  set Φ : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun q ω => w q * (g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2)
  have hpt : ∀ ω, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re = ∑' q, Φ q ω := by
    intro ω
    rw [P.quad_Gp hh.ne' (hsg ω) y, Complex.ofReal_re, ← tsum_mul_left]
    congr 1; funext q; simp only [Φ, w, hals]; ring
  have hint : ∀ q, Integrable (Φ q) (volume.restrict (P.cell h)) := fun q =>
    (((hCg hh k (vq q) ht hk).1).const_mul (w q)).integrableOn
  -- `∫_C ‖Φ_q‖ ≤ w_q S_g C_f W f(k_q)`
  have hnb : ∀ q, ∫ ω in P.cell h, ‖Φ q ω‖ ≤ w q * Sg * (Cf * f (P.als h k q) * W) := by
    intro q
    have hfi := (hCf hh k (vq q) ht hk).1
    calc ∫ ω in P.cell h, ‖Φ q ω‖
        ≤ ∫ ω in P.cell h, w q * Sg * (f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
            (hfi.const_mul _).integrableOn (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Φ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw q),
            abs_of_nonneg (sq_nonneg ‖F (WithLp.toLp 2 (ω - k))‖)]
          have := hgf (ω + vq q)
          have h2 : 0 ≤ ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 := sq_nonneg _
          calc w q * (|g (ω + vq q)| * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2)
              ≤ w q * (Sg * f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h2) (hw q)
            _ = _ := by ring
      _ ≤ ∫ ω, w q * Sg * (f (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) :=
          setIntegral_le_integral (hfi.const_mul _) (Filter.Eventually.of_forall fun ω => by
            have := hfpos (ω + vq q); have := hw q; positivity)
      _ = w q * Sg * qnorm (fun x : E => f (WithLp.ofLp x)) F (WithLp.toLp 2 (k + vq q)) := by
          rw [integral_const_mul, integral_shift_eq_qnorm]
      _ ≤ w q * Sg * (Cf * f (P.als h k q) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw q) hSg)
          rw [hals]
          simpa using GaussianLean.TaperGrid.qnorm_le hf hF hc (WithLp.toLp 2 (k + vq q))
  have hsq := P.summable_quad_uq hh.ne' (hsf k) y
  have hsum : Summable fun q => ∫ ω in P.cell h, ‖Φ q ω‖ := by
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun ω => norm_nonneg _) hnb ?_
    refine (hsq.mul_left (Sg * Cf * W)).congr fun q => ?_
    simp only [w]; ring
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hsI : Summable fun q => ∫ ω in P.cell h, Φ q ω :=
    Summable.of_norm_bounded hsum fun q => norm_integral_le_integral_norm _
  have hsM : Summable fun q => w q * (N * g (k + vq q)) := by
    refine ((P.summable_quad_uq hh.ne' (hsg k) y).mul_left N).congr fun q => ?_
    simp only [w, hals]; ring
  have hL : (∫ ω in P.cell h, ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2 * (star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re) =
      ∑' q, ∫ ω in P.cell h, Φ q ω := by
    rw [hswap]; exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hM : N * (star y ⬝ᵥ (P.Gp h g k *ᵥ y)).re = ∑' q, w q * (N * g (k + vq q)) := by
    rw [P.quad_Gp hh.ne' (hsg k) y, Complex.ofReal_re, ← tsum_mul_left]
    congr 1; funext q; simp only [w, hals]; ring
  have hR : (star y ⬝ᵥ (P.Gp h f k *ᵥ y)).re = ∑' q, w q * f (k + vq q) := by
    rw [P.quad_Gp hh.ne' (hsf k) y, Complex.ofReal_re]
    congr 1; funext q; simp only [w, hals]; ring
  rw [hL, hM, hR, ← hsI.tsum_sub hsM, ← tsum_mul_left]
  have hsR : Summable fun q => (C * (1 + R) ^ (-M') + η) * (w q * f (k + vq q)) := by
    refine (hsq.mul_left (C * (1 + R) ^ (-M') + η)).congr fun q => ?_
    simp only [w, hals]; ring
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hsR.hasSum fun q => ?_
  rw [Real.norm_eq_abs]
  have H := hρ hh k (vq q) ht hk (hkq q)
  have e : (∫ ω in P.cell h, Φ q ω) - w q * (N * g (k + vq q)) =
      w q * ((∫ ω in P.cell h, g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - N * g (k + vq q)) := by
    simp only [Φ]; rw [integral_const_mul]; ring
  rw [e, abs_mul, abs_of_nonneg (hw q)]
  calc w q * |(∫ ω in P.cell h, g (ω + vq q) * ‖F (WithLp.toLp 2 (ω - k))‖ ^ 2) - N * g (k + vq q)|
      ≤ w q * ((C * (1 + R) ^ (-M') + η) * f (k + vq q)) := mul_le_mul_of_nonneg_left H (hw q)
    _ = _ := by ring

/-- **The per-block numerator, main term** (l.474-476): for a Hermitian block symbol `𝔅_k = Σ_iλ_iu_iu_i^*`,
`|Re tr(𝔅_kX_k) - A^{-2}(∫|𝓕χ|²)Re tr(𝔅_kS^*G'_h[g](k)S)| ≤ Σ_i|λ_i|qErr(y_i)∫|g|
  + Σ_i|λ_i|A^{-2}(C(1+c₀/h)^{-M'} + η)Re((Su_i)^*G'_h[f](k)(Su_i))`
(`trace_blockX_approx` + `cell_num_asymp`); with `𝔅_k = S^*G'_h[g](k)S` the main term is `A^{-2}(∫|𝓕χ|²)tr𝔅_k²`. -/
theorem trace_blockX_main_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ) {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        ∑ i, |hB.eigenvalues i| * ((h ^ d * |P.B.det|)⁻¹ ^ 2 *
          ((C * (1 + t) ^ (-M') + η) *
            (star (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) ⬝ᵥ
              (P.Gp h f k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))).re)) := by
  have hFn : Taper.RapidDecay fun x => angFT χ (-x) := rapidDecay_comp_neg hFr
  have hFnc : Continuous fun x : E => angFT χ (-x) := hFc.comp continuous_neg
  obtain ⟨C, hC0, hA⟩ := P.cell_num_asymp_sep hf hgm hSg hgf hslow hFn hFnc M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 k {t} ht hk hkq hsf {n} rr lam hcov hinj S Bk hB => ?_⟩
  have hs : ∀ ω, Summable fun q => |g (P.als h ω q)| := fun ω =>
    Summable.of_nonneg_of_le (fun q => abs_nonneg _) (fun q => hgf _) ((hsf ω).mul_left Sg)
  have H1 := P.trace_blockX_approx_sep hh hh1 hr hrN rr lam hgm hgi hge hs hc hN hg hFc hCχ hF hcov hinj ht hk S hB
  set A2 := (h ^ d * |P.B.det|)⁻¹ ^ 2
  have hA2 : 0 ≤ A2 := by positivity
  set u : Fin p → Fin p → ℂ := fun i r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i
  have hDD : ∀ x : Fin p → ℂ, (P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, P.conj_mul_Dph, one_mulVec]
  have hNn : (∫ ζ, ‖angFT χ (-ζ)‖ ^ 2) = ∫ ζ, ‖angFT χ ζ‖ ^ 2 :=
    integral_neg_eq_self (fun ζ => ‖angFT χ ζ‖ ^ 2) volume
  set N0 := ∫ ζ, ‖angFT χ ζ‖ ^ 2
  -- per-eigenvector main term
  have hI : ∀ i, |(∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re| ≤
      A2 * ((C * (1 + t) ^ (-M') + η) *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h f k *ᵥ (S *ᵥ u i))).re) := by
    intro i
    have H := hρ hh k ht hk hkq hsf (S *ᵥ u i)
    rw [hNn] at H
    simp only [hDD]
    have e : (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) - A2 * N0 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re =
        A2 * ((∫ ω in P.cell h, ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) -
          N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by
      have hi : (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re) =
          A2 * ∫ ω in P.cell h, ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
            (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g ω *ᵥ (S *ᵥ u i))).re := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [mul_assoc])
      rw [hi]; ring
    rw [e, abs_mul, abs_of_nonneg hA2]
    exact mul_le_mul_of_nonneg_left H hA2
  have hT : (Bk * (Sᴴ * P.Gp h g k * S)).trace.re =
      ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re := by
    rw [trace_herm_mul hB, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, quad_conjTranspose]
  rw [hT]
  set M := ∑ i, hB.eigenvalues i * ∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re
  have H2 : |M - A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re| ≤
      ∑ i, |hB.eigenvalues i| * (A2 * ((C * (1 + t) ^ (-M') + η) *
        (star (S *ᵥ u i) ⬝ᵥ (P.Gp h f k *ᵥ (S *ᵥ u i))).re)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e : hB.eigenvalues i * (∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) =
        hB.eigenvalues i * ((∫ ω in P.cell h, A2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
        (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))) ⬝ᵥ
          (P.Gp h g ω *ᵥ ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ u i))))).re) -
        A2 * N0 * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left (hI i) (abs_nonneg _)
  have e3 : (Bk * P.blockX h g χ k rr lam S).trace.re -
      A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re =
      ((Bk * P.blockX h g χ k rr lam S).trace.re - M) +
      (M - A2 * N0 * ∑ i, hB.eigenvalues i * (star (S *ᵥ u i) ⬝ᵥ (P.Gp h g k *ᵥ (S *ᵥ u i))).re) := by ring
  rw [e3]
  exact (abs_add_le _ _).trans (add_le_add H1 H2)

/-- **The per-block numerator, whitened** (`S^*G'_h[f](k)S = 1`, the near-band normalisation of the test):
`|Re tr(𝔅_kX_k) - A^{-2}(∫|𝓕χ|²)Re tr(𝔅_kS^*G'_h[g](k)S)| ≤ Σ_i|λ_i|qErr(y_i)∫|g| + A^{-2}(C(1+c₀/h)^{-M'}+η)Σ_i|λ_i|`;
for `𝔅_k = S^*G'_h[g](k)S` the main term is `A^{-2}(∫|𝓕χ|²)tr𝔅_k²`. -/
theorem trace_blockX_main_whiten_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ k : Fin d → ℝ,
      ∀ {t : ℝ}, 0 < t → P.KIn h t k →
      (∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h k q) : E)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (S : Matrix (Fin p) (Fin p) ℂ), Sᴴ * P.Gp h f k * S = 1 →
      ∀ {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian),
      |(Bk * P.blockX h g χ k rr lam S).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) * (Bk * (Sᴴ * P.Gp h g k * S)).trace.re| ≤
        ∑ i, |hB.eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |g ω|) +
        (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
          ∑ i, |hB.eigenvalues i| := by
  obtain ⟨C, hC0, hA⟩ := P.trace_blockX_main_sep hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 k {t} ht hk hkq hsf {n} rr lam hcov hinj S hS Bk hB => ?_⟩
  refine (hρ hh hh1 k ht hk hkq hsf rr lam hcov hinj S hB).trans (le_of_eq ?_)
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re_whiten_eigvec hS hB i]
  ring

/-- **The numerator of the taper test, summed over the blocks** (whitened, `S_m^*G'_h[f](k_m)S_m = 1`):
`|Re tr(𝔅U^*Σ[g]U) - A^{-2}(∫|𝓕χ|²)Σ_mRe tr(𝔅_mS_m^*G'_h[g](k_m)S_m)| ≤ Σ_m(Σ_i|λ_{m,i}|qErr(y_{m,i})∫|g|
  + A^{-2}(C(1+c₀/h)^{-M'}+η)Σ_i|λ_{m,i}|)`, `𝔅 = ⊕_m𝔅_m` (`trace_blkSym_taperCols` + `trace_blockX_main_whiten`). -/
theorem taperCols_num_main_sep {f g : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hgm : Measurable g) {Sg : ℝ} (hSg : 0 ≤ Sg)
    (hgf : ∀ ω, |g ω| ≤ Sg * f ω)
    (hslow : ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |g (WithLp.ofLp (ζ + k)) - g (WithLp.ofLp k)| ≤ ε * f (WithLp.ofLp k))
    (hgi : Integrable g) (hge : ∀ v, g (-v) = g v)
    {r N Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ N) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : GaussianLean.Poisson.Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hFr : Taper.RapidDecay (angFT χ)) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l) →
      (∀ i j, rr i = rr j → lam i = lam j → i = j) →
      ∀ (L : ℝ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ}
        (e : Fin M ≃ K × Fin p) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hBm : ∀ m, (Bm m).IsHermitian),
      ∀ {t : ℝ}, 0 < t → (∀ m ∈ K, P.KIn h t (WithLp.ofLp (lat L m))) →
      (∀ m ∈ K, ∀ q, ρ ≤ ‖(WithLp.toLp 2 (P.als h (WithLp.ofLp (lat L m)) q) : E)‖) →
      (∀ m ∈ K, (S m)ᴴ * P.Gp h f (WithLp.ofLp (lat L m)) * S m = 1) →
      |(blkSym K e Bm * ((P.taperCols h χ L rr lam K S e)ᴴ *
          (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
            (fun ω => g (WithLp.ofLp ω))).map (fun x : ℝ => (x : ℂ)) * P.taperCols h χ L rr lam K S e)).trace.re -
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (∫ ζ, ‖angFT χ ζ‖ ^ 2) *
            ∑ m ∈ K, (Bm m * ((S m)ᴴ * P.Gp h g (WithLp.ofLp (lat L m)) * S m)).trace.re| ≤
        ∑ m ∈ K, (∑ i, |(hBm m).eigenvalues i| * (P.qErrS h r N Cχ t
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ fun r => ((hBm m).eigenvectorUnitary : Matrix _ _ ℂ) r i)) *
            ∫ ω, |g ω|) +
          (h ^ d * |P.B.det|)⁻¹ ^ 2 * (C * (1 + t) ^ (-M') + η) *
            ∑ i, |(hBm m).eigenvalues i|) := by
  obtain ⟨C, hC0, hA⟩ :=
    P.trace_blockX_main_whiten_sep hf hgm hSg hgf hslow hgi hge hr hrN hc hN hg hFc hCχ hF hFr M' hM'
  refine ⟨C, hC0, fun η hη => ?_⟩
  obtain ⟨ρ, hρ⟩ := hA η hη
  refine ⟨ρ, fun {h} hh hh1 hsf {n} rr lam hcov hinj L K S {M} e Bm hBm {t} ht hK hKρ hSw => ?_⟩
  rw [P.trace_blkSym_taperCols, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact hρ hh hh1 _ ht (hK m hm) (hKρ m hm) hsf rr lam hcov hinj (S m) (hSw m hm) (hBm m)

end MLEJets.Periodic.PerPattern
