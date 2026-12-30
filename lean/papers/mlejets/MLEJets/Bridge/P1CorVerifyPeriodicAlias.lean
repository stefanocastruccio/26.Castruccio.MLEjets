import MLEJets.Bridge.P1CorVerifyPeriodicChrist
import GaussianLean.Fourier.ChristoffelAlias

/-!
# `cor:verify`(b), periodic designs: the alias-summed scalar Christoffel bound and the fibre representation

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, "Upper bound" (l.458-466): `y^*G_hc(ω) = Σ_qφ(ω_q)\bar z_qf(ω_q)`,
the Cauchy–Schwarz inequality over `(q, ζ)` with the disjoint balls `B(ω_q, R)`, `R < π/(h‖B‖)`, the slow variation
`f(ω_q)/f(ω_q-ζ) ≤ 1+ε` for every `q` when `|ω| ≥ ρ₀` (in the Voronoi cell `|ω_q| ≥ |ω|`), and the lattice sum
`Σ_q(1+|ω_q-ξ|)^{-M} ≤ C` for the tail; result `|y^*G_hc(ω)|² ≤ (1+ε)|D|(2π)^{-d}y^*G_hy‖φ‖²`.

General / pattern-level (namespace `MLEJets.Periodic.PerPattern`, Euclidean coordinates `E = ℝ^d`):
* `dualE h k = (2π/h)B^{-⊤}k ∈ E`, `toLp_als`: `ω_q = ω + dualE h k`.
* **`norm_dualE_sub_ge`**: the dual points are `(2π/h)/‖Bᵀ‖_F` apart.
* **`tsum_dualE_rpow_le`**: `Σ_q(1+|y+2πq/h|)^{-r} ≤ ‖Bᵀ‖_F^r C_{r,d}` for `r > d`, `0 < h ≤ 1`.
* `norm_als_ge`: on the cell, `|ω_q| ≥ |ω|`.
* **`christoffel_alias_periodic`**: the alias-summed sharp bound `Σ_qF(ω_q)|p(ω_q)|² ≤ (1+ε)|D̄|(2π)^{-d}‖p‖²_F`
  at every `ω` where `F` varies slowly at all aliases, for `R < π/(h‖Bᵀ‖_F)`; and the everywhere bound `≤ C₀‖p‖²_F`.
* **`christoffel_alias_far`**: the same on the cell for `|ω| ≥ ρ`, under the slow-variation hypothesis
  `F(ξ) ≤ (1+η)F(ξ-ζ)` for `|ξ| ≥ ρ`, `|ζ| ≤ R` (`ass:f`(ii)).
* **`fibre_repr`**: `y^*G_h(ω)c = Σ_qf(ω_q)φ_q\bar z_q(y)` with `φ_q = Σ_sc_s\bar w_{q,s}`.
* `inner_toLp_dot`, `B_dot_dual`, **`trigPoly_fibre`**: a trigonometric polynomial with frequencies `h(x_s + Bλ)` has
  `\bar p(ω_q) = Σ_sc_s(ω)\bar w_{q,s}` with `c` independent of the alias (the fibre coordinates of `φ`).
* **`matrix_christoffel_far`**: the combination with `alias_christoffel`:
  `|Σ_qf(ω_q)φ_q\bar z_q(y)|² ≤ (1+ε)|D̄|(2π)^{-d}N·y^*G_hy` for `φ_q = \bar p(ω_q)`, `p` a trigonometric polynomial
  with frequencies in `D`, `∫|p|²f ≤ N`, `ω` in the cell, `|ω| ≥ ρ`; **`matrix_christoffel_all`**: `≤ C₀N·y^*G_hy`
  at every `ω`.
* The Bessel step (general, `n`-indexed matrices): `sum_normSq_le_of_dual` (`Σ_i|ℓ_i|² ≤ A` from
  `|Σβ_iℓ_i|² ≤ AΣ|β_i|²`), `kerMat c = Σ_ic_ic_i^*`, `quad_kerMat`, `conj_form`, **`kerMat_le_of_christoffel`**
  (`K_T ≤ CG⁻¹` from the bound for each `φ ∈ V`), **`trace_kerMat_le`** (`Re tr(MG⁻¹MK_T) ≤ C Re tr{(G⁻¹M)²}`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean Filter Topology GaussianLean.Christoffel Module
open scoped ENNReal ComplexOrder

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace PerPattern

variable (P : PerPattern d p)

/-- The dual-lattice translate `(2π/h)B^{-⊤}k` in Euclidean coordinates. -/
def dualE (h : ℝ) (k : Fin d → ℤ) : E := WithLp.toLp 2 ((2 * π / h) • P.dual k)

lemma toLp_als (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) :
    (WithLp.toLp 2 (P.als h ω k) : E) = WithLp.toLp 2 ω + P.dualE h k := by
  simp only [als, dualE, WithLp.toLp_add]

lemma dual_sub (k k' : Fin d → ℤ) : P.dual k - P.dual k' = P.dual (k - k') := by
  simp only [dual, GaussianLean.intVec_sub, mulVec_sub]

/-- **The dual points are separated**: `|dualE k - dualE k'| ≥ (2π/h)/‖Bᵀ‖_F` for `k ≠ k'`. -/
lemma norm_dualE_sub_ge {h : ℝ} (hh : 0 < h) {k k' : Fin d → ℤ} (hk : k ≠ k') :
    2 * π / h / √(frob P.Bᵀ) ≤ ‖P.dualE h k - P.dualE h k'‖ := by
  have e : P.dualE h k - P.dualE h k' = WithLp.toLp 2 ((2 * π / h) • P.dual (k - k')) := by
    simp only [dualE, ← WithLp.toLp_sub, ← smul_sub, dual_sub]
  have hsq : ‖P.dualE h k - P.dualE h k'‖ ^ 2 = (2 * π / h) ^ 2 * (P.dual (k - k') ⬝ᵥ P.dual (k - k')) := by
    rw [e, norm_toLp_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hge := P.dual_dot_ge (sub_ne_zero.2 hk)
  have hF := frob_pos P.Bᵀ
  have hc : 0 < 2 * π / h := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.2 hF)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hF.le, hsq]
  have : (2 * π / h) ^ 2 * (1 / frob P.Bᵀ) ≤ (2 * π / h) ^ 2 * (P.dual (k - k') ⬝ᵥ P.dual (k - k')) :=
    mul_le_mul_of_nonneg_left hge (by positivity)
  rw [mul_one_div, div_le_iff₀ hF] at this
  linarith

/-- `|Bᵀy + 2πk/h| ≤ ‖Bᵀ‖_F|y + dualE k|`. -/
lemma norm_BT_le (h : ℝ) (y : E) (k : Fin d → ℤ) :
    ‖(WithLp.toLp 2 (P.Bᵀ *ᵥ WithLp.ofLp y) : E) + dualPt h k‖ ≤ √(frob P.Bᵀ) * ‖y + P.dualE h k‖ := by
  have e : (WithLp.toLp 2 (P.Bᵀ *ᵥ WithLp.ofLp y) : E) + dualPt h k =
      WithLp.toLp 2 (P.Bᵀ *ᵥ WithLp.ofLp (y + P.dualE h k)) := by
    have h1 : P.Bᵀ *ᵥ ((2 * π / h) • P.dual k) = (2 * π / h) • intVec k := by
      rw [mulVec_smul, BT_dual]
    ext i
    simp only [dualE, WithLp.ofLp_add, mulVec_add, h1, dualPt, PiLp.add_apply, latticePt_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
  rw [e]
  have h1 := mulVec_dot_le P.Bᵀ (WithLp.ofLp (y + P.dualE h k))
  rw [← norm_toLp_sq, ← norm_toLp_sq, WithLp.toLp_ofLp] at h1
  have hF := frob_pos P.Bᵀ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hF.le]
  exact h1

/-- **The lattice sum over the dual lattice**: for `r > d`, `0 < h ≤ 1`,
`Σ_k(1+|y+dualE k|)^{-r} ≤ ‖Bᵀ‖_F^r C_{r,d}` (`C_{r,d} = foldOneConst 1 r d`). -/
theorem tsum_dualE_rpow_le {h r : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (y : E) :
    ∑' k, ENNReal.ofReal ((1 + ‖y + P.dualE h k‖) ^ (-r)) ≤
      ENNReal.ofReal (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d) := by
  set L := √(frob P.Bᵀ)
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = √1 by simp]; refine Real.sqrt_le_sqrt ?_
    unfold frob; have : 0 ≤ ∑ i, ∑ j, P.Bᵀ i j ^ 2 := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have hr0 : 0 ≤ r := (Nat.cast_nonneg d).trans hr.le
  set z : E := WithLp.toLp 2 (P.Bᵀ *ᵥ WithLp.ofLp y)
  have hterm : ∀ k, ENNReal.ofReal ((1 + ‖y + P.dualE h k‖) ^ (-r)) ≤
      ENNReal.ofReal (L ^ r) * ENNReal.ofReal ((1 + ‖z + dualPt h k‖) ^ (-r)) := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := P.norm_BT_le h y k
    have hpos : 0 < (1 + ‖z + dualPt h k‖) / L := by positivity
    have hle : (1 + ‖z + dualPt h k‖) / L ≤ 1 + ‖y + P.dualE h k‖ := by
      rw [div_le_iff₀ hL0]
      nlinarith [norm_nonneg (y + P.dualE h k)]
    calc (1 + ‖y + P.dualE h k‖) ^ (-r) ≤ ((1 + ‖z + dualPt h k‖) / L) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      _ = L ^ r * (1 + ‖z + dualPt h k‖) ^ (-r) := by
          rw [Real.div_rpow (by positivity) hL0.le, Real.rpow_neg hL0.le, div_inv_eq_mul, mul_comm]
  calc ∑' k, ENNReal.ofReal ((1 + ‖y + P.dualE h k‖) ^ (-r))
      ≤ ∑' k, ENNReal.ofReal (L ^ r) * ENNReal.ofReal ((1 + ‖z + dualPt h k‖) ^ (-r)) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (L ^ r) * ∑' k, ENNReal.ofReal ((1 + ‖z + dualPt h k‖) ^ (-r)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (L ^ r) * ENNReal.ofReal (GaussianLean.foldOneConst 1 r d) := by
        gcongr; exact tsum_lattice_rpow_le hh hh1 hr z
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- **In the Voronoi cell every alias has at least the modulus of `ω`**: `|ω| ≤ |ω_q|`. -/
lemma norm_als_ge {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∈ P.cell h) (k : Fin d → ℤ) :
    ‖(WithLp.toLp 2 ω : E)‖ ≤ ‖(WithLp.toLp 2 (P.als h ω k) : E)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_toLp_sq, norm_toLp_sq]
  exact hω k

/-- **The alias-summed Christoffel bounds for a periodic pattern** (`‖p‖²_F = ∫_{ℝ^d}|p|²F`). For bounded `D` with
`|D̄| > 0`, `C_F ≥ 0`, `M`:
(1) there is `C₀` with `Σ_kF(ω+dualE k)|p(ω+dualE k)|² ≤ C₀N` for every `ω`, `0 < h ≤ 1`;
(2) for every `ε > 0` there are `R ≥ 0`, `η > 0` with `Σ_kF(ω_k)|p(ω_k)|² ≤ (1+ε)|D̄|(2π)^{-d}N` whenever
`R < π/(h‖Bᵀ‖_F)` and `F(ω_k) ≤ (1+η)F(ω_k-ζ)` for every `k`, `|ζ| ≤ R`.
The constants depend only on `D`, `C_F`, `M`, `ε` and the pattern. -/
theorem christoffel_alias_periodic {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ F : E → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) → ∀ (ω : E) (a : E → ℂ) (N : ℝ), 0 ≤ N →
      wnorm F (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun k => F (ω + P.dualE h k) * ‖trigPoly T a (ω + P.dualE h k)‖ ^ 2) ∧
      ∑' k, F (ω + P.dualE h k) * ‖trigPoly T a (ω + P.dualE h k)‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ R η : ℝ, 0 ≤ R ∧ 0 < η ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob P.Bᵀ)) →
      ∀ F : E → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) → ∀ ω : E,
      (∀ k ζ, ‖ζ‖ ≤ R → F (ω + P.dualE h k) ≤ (1 + η) * F (ω + P.dualE h k - ζ)) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → wnorm F (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun k => F (ω + P.dualE h k) * ‖trigPoly T a (ω + P.dualE h k)‖ ^ 2) ∧
      ∑' k, F (ω + P.dualE h k) * ‖trigPoly T a (ω + P.dualE h k)‖ ^ 2 ≤
        (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N) := by
  set r : ℝ := d + 1
  have hr : (d : ℝ) < r := by simp [r]
  set Cd := √(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d
  have hCd : 0 ≤ Cd := mul_nonneg (by positivity) (GaussianLean.foldOneConst_nonneg zero_le_one)
  have hF0 := frob_pos P.Bᵀ
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C₀, hC₀, hb⟩ := christoffel_alias_bound hD CF M r Cd hCF hCd
    refine ⟨C₀, hC₀, fun h hh hh1 F hF hFm hratio T hT ω a N hN0 hN => ?_⟩
    exact hb F hF hFm hratio T hT (P.dualE h) (fun i j hij => lt_of_lt_of_le (by positivity)
      (P.norm_dualE_sub_ge hh hij)) (P.tsum_dualE_rpow_le hh hh1 hr) ω a N hN0 hN
  · obtain ⟨R, η, hR, hη, hs⟩ := christoffel_alias_sharp hD hD0 CF M r Cd hCF hCd ε hε
    refine ⟨R, η, hR, hη, fun h hh hh1 hRh F hF hFm hratio T hT ω hκ a N hN0 hN => ?_⟩
    refine hs F hF hFm hratio T hT (P.dualE h) (fun i j hij => ?_) (P.tsum_dualE_rpow_le hh hh1 hr) ω hκ a N
      hN0 hN
    refine lt_of_lt_of_le ?_ (P.norm_dualE_sub_ge hh hij)
    have hL := Real.sqrt_pos.2 hF0
    rw [lt_div_iff₀ (mul_pos hh hL)] at hRh
    rw [lt_div_iff₀ hL, lt_div_iff₀ hh]
    nlinarith

/-- **The alias-summed sharp Christoffel bound away from the origin on the cell** (paper: "for `|ω| ≥ ρ₀`; in the
Voronoi cell `|ω_q| ≥ |ω|`"): under the slow variation of `F` (for every `R`, `η > 0` there is `ρ` with
`F(ξ) ≤ (1+η)F(ξ-ζ)` for `|ξ| ≥ ρ`, `|ζ| ≤ R`), for every `ε > 0` there are `ρ` and `R` with
`Σ_kF(ω_k)|p(ω_k)|² ≤ (1+ε)|D̄|(2π)^{-d}‖p‖²_F` for `ω ∈ C_{h,Λ}`, `|ω| ≥ ρ`, `0 < h ≤ 1`, `R < π/(h‖Bᵀ‖_F)`. -/
theorem christoffel_alias_far {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) (F : E → ℝ) (hF : ∀ x, 0 < F x) (hFm : Measurable F)
    (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R → F ξ ≤ (1 + η) * F (ξ - ζ)) :
    ∀ ε > 0, ∃ ρ R : ℝ, 0 ≤ R ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob P.Bᵀ)) →
      ∀ ω ∈ P.cell h, ρ ≤ ‖(WithLp.toLp 2 ω : E)‖ →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N →
      wnorm F (trigPoly T a) ≤ ENNReal.ofReal N →
      Summable (fun k => F (WithLp.toLp 2 (P.als h ω k)) * ‖trigPoly T a (WithLp.toLp 2 (P.als h ω k))‖ ^ 2) ∧
      ∑' k, F (WithLp.toLp 2 (P.als h ω k)) * ‖trigPoly T a (WithLp.toLp 2 (P.als h ω k))‖ ^ 2 ≤
        (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N := by
  intro ε hε
  obtain ⟨-, hsharp⟩ := P.christoffel_alias_periodic hD hD0 CF M hCF
  obtain ⟨R, η, hR, hη, hs⟩ := hsharp ε hε
  obtain ⟨ρ, hρ⟩ := hslow R η hη
  refine ⟨ρ, R, hR, fun h hh hh1 hRh ω hω hωρ T hT a N hN0 hN => ?_⟩
  simp only [P.toLp_als]
  refine hs h hh hh1 hRh F hF hFm hratio T hT _ (fun k ζ hζ => ?_) a N hN0 hN
  refine hρ _ ?_ ζ hζ
  rw [← P.toLp_als]
  exact hωρ.trans (P.norm_als_ge hω k)

/-- **The fibre representation** (l.461): for `c ∈ ℂ^p`, `y^*G_h(ω)c = Σ_qf(ω_q)φ_q\bar z_q(y)` with
`φ_q = Σ_sc_s\bar w_{q,s}` (`= φ(ω_q)` for `φ = Σ_sc_se^{-iω·hx_s}`, `c` periodic). -/
theorem fibre_repr {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (y c : Fin p → ℂ) :
    star y ⬝ᵥ (P.G h f ω *ᵥ c) = ∑' k, (f (P.als h ω k) : ℂ) *
      ((∑ s, c s * (starRingEnd ℂ) (P.wv h ω k s)) * (starRingEnd ℂ) (P.zq h ω k y)) := by
  set F : (Fin d → ℤ) → ℝ := fun k => f (P.als h ω k)
  set w := P.wv h ω
  have hT : ∀ r s, Summable fun k =>
      (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * c s) := by
    intro r s
    refine Summable.of_norm_bounded (hs.abs.mul_right (‖y r‖ * ‖c s‖)) fun k => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, w, norm_wv, mul_one]
    exact le_of_eq (by ring)
  have e1 : star y ⬝ᵥ (P.G h f ω *ᵥ c) = ∑ r, ∑ s, ∑' k,
      (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * c s) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [G_apply, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  rw [e1]
  have e2 : ∀ r, ∑ s, ∑' k, (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * c s) =
      ∑' k, ∑ s, (F k : ℂ) * ((starRingEnd ℂ) (y r) * (w k r * (starRingEnd ℂ) (w k s)) * c s) := fun r =>
    (Summable.tsum_finsetSum fun s _ => hT r s).symm
  simp only [e2]
  rw [← Summable.tsum_finsetSum fun r _ => summable_sum fun s _ => hT r s]
  refine tsum_congr fun k => ?_
  have hz : (starRingEnd ℂ) (P.zq h ω k y) = ∑ r, (starRingEnd ℂ) (y r) * w k r := by
    simp only [zq, map_sum, map_mul, Complex.conj_conj, w]
  rw [hz, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [w]; ring

lemma inner_toLp_dot (u v : Fin d → ℝ) : inner ℝ (WithLp.toLp 2 u : E) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `(Bλ)·(B^{-⊤}k) = λ·k ∈ ℤ`. -/
lemma B_dot_dual (lam k : Fin d → ℤ) : (P.B *ᵥ intVec lam) ⬝ᵥ P.dual k = ((∑ i, lam i * k i : ℤ) : ℝ) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, BT_dual]
  simp only [intVec, dotProduct]; push_cast; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The fibre representation of a design trigonometric polynomial**: for frequencies `t = h(x_s + Bλ)`, the
conjugate `\bar p(ω_q)` is `Σ_sc_s\bar w_{q,s}` with `c` depending on `ω` only (not on the alias `q`): `c_s(ω)` is
`(2π/h)Λ^*`-periodic, `φ = Σ_sc_se^{-iω·hx_s}` in the paper's convention. -/
theorem trigPoly_fibre {h : ℝ} (hh : h ≠ 0) (T : Finset E)
    (hT : ∀ t ∈ T, ∃ s lam, t = WithLp.toLp 2 (h • (P.x s + P.B *ᵥ intVec lam))) (a : E → ℂ) (ω : Fin d → ℝ) :
    ∃ c : Fin p → ℂ, ∀ k, (starRingEnd ℂ) (trigPoly T a (WithLp.toLp 2 (P.als h ω k))) =
      ∑ s, c s * (starRingEnd ℂ) (P.wv h ω k s) := by
  classical
  rcases isEmpty_or_nonempty (Fin p) with hp | hp
  · refine ⟨0, fun k => ?_⟩
    have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
      obtain ⟨s, -⟩ := hT t ht; exact hp.elim s
    simp [hT0, trigPoly]
  choose! sf lf hsl using hT
  set b : E → ℂ := fun t => (starRingEnd ℂ) (a t) *
    Complex.exp (-(Complex.I * (((h • (P.B *ᵥ intVec (lf t))) ⬝ᵥ ω : ℝ) : ℂ)))
  refine ⟨fun s => ∑ t ∈ T with sf t = s, b t, fun k => ?_⟩
  have key : ∀ t ∈ T, (starRingEnd ℂ) (a t * wave t (WithLp.toLp 2 (P.als h ω k))) =
      b t * (starRingEnd ℂ) (P.wv h ω k (sf t)) := by
    intro t ht
    set n : ℤ := ∑ i, lf t i * k i
    have hθ : inner ℝ t (WithLp.toLp 2 (P.als h ω k) : E) = (h • (P.B *ᵥ intVec (lf t))) ⬝ᵥ ω +
        P.als h ω k ⬝ᵥ (h • P.x (sf t)) + 2 * π * (n : ℝ) := by
      rw [show inner ℝ t (WithLp.toLp 2 (P.als h ω k) : E) =
          inner ℝ (WithLp.toLp 2 (h • (P.x (sf t) + P.B *ᵥ intVec (lf t))) : E) (WithLp.toLp 2 (P.als h ω k))
          by rw [← hsl t ht], inner_toLp_dot]
      have hB := P.B_dot_dual (lf t) k
      simp only [als, smul_add, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hB]
      rw [dotProduct_comm (P.x (sf t)) ω, dotProduct_comm (P.x (sf t)) (P.dual k)]
      field_simp
      ring
    have h1 : Complex.exp ((-n : ℤ) * (2 * π * Complex.I)) = 1 := Complex.exp_int_mul_two_pi_mul_I (-n)
    push_cast at h1
    rw [map_mul, wave, wv, ← Complex.exp_conj, ← Complex.exp_conj, hθ]
    simp only [b]
    rw [mul_assoc ((starRingEnd ℂ) (a t)), ← Complex.exp_add]
    congr 1
    have e : (starRingEnd ℂ) (((h • (P.B *ᵥ intVec (lf t)) ⬝ᵥ ω + P.als h ω k ⬝ᵥ (h • P.x (sf t)) +
        2 * π * (n : ℝ) : ℝ) : ℂ) * Complex.I) = (-(Complex.I * (((h • (P.B *ᵥ intVec (lf t))) ⬝ᵥ ω : ℝ) : ℂ)) +
        (starRingEnd ℂ) (Complex.I * ((P.als h ω k ⬝ᵥ (h • P.x (sf t)) : ℝ) : ℂ))) + (-n) * (2 * π * Complex.I) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [e, Complex.exp_add, h1, mul_one]
  rw [trigPoly, map_sum, Finset.sum_congr rfl key,
    ← Finset.sum_fiberwise T sf (fun t => b t * (starRingEnd ℂ) (P.wv h ω k (sf t)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.1 ht).2]

/-- **The matrix Christoffel bound away from the origin, in the form `|y^*G_hc|² ≤ (1+ε)|D̄|(2π)^{-d}N·y^*G_hy`**
(l.461-464): `f > 0` measurable with the ratio bound and slow variation (in Euclidean coordinates), `p` a
trigonometric polynomial with frequencies in `D` and `∫|p|²f ≤ N`, `φ_q = \bar p(ω_q)`; for `ω ∈ C_{h,Λ}`,
`|ω| ≥ ρ`, `0 < h ≤ 1`, `R < π/(h‖Bᵀ‖_F)`. With `trigPoly_fibre` and `fibre_repr` the left side is `|y^*G_hc_φ(ω)|²`. -/
theorem matrix_christoffel_far {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) (f : (Fin d → ℝ) → ℝ) (hf : ∀ x, 0 < f x)
    (hfm : Measurable fun x : E => f (WithLp.ofLp x))
    (hratio : ∀ ω ζ : E, f (WithLp.ofLp ω) ≤ CF * (1 + ‖ζ‖) ^ M * f (WithLp.ofLp (ω - ζ)))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      f (WithLp.ofLp ξ) ≤ (1 + η) * f (WithLp.ofLp (ξ - ζ))) :
    ∀ ε > 0, ∃ ρ R : ℝ, 0 ≤ R ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob P.Bᵀ)) →
      ∀ ω ∈ P.cell h, ρ ≤ ‖(WithLp.toLp 2 ω : E)‖ → Summable (fun k => f (P.als h ω k)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N →
      wnorm (fun x => f (WithLp.ofLp x)) (trigPoly T a) ≤ ENNReal.ofReal N → ∀ y : Fin p → ℂ,
      ‖∑' k, (f (P.als h ω k) : ℂ) * ((starRingEnd ℂ) (trigPoly T a (WithLp.toLp 2 (P.als h ω k))) *
        (starRingEnd ℂ) (P.zq h ω k y))‖ ^ 2 ≤
      (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re * ((1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N) := by
  intro ε hε
  obtain ⟨ρ, R, hR, H⟩ := P.christoffel_alias_far hD hD0 CF M hCF (fun x => f (WithLp.ofLp x)) (fun x => hf _) hfm
    hratio hslow ε hε
  refine ⟨ρ, R, hR, fun h hh hh1 hRh ω hω hωρ hs T hT a N hN0 hN y => ?_⟩
  obtain ⟨hsum, hle⟩ := H h hh hh1 hRh ω hω hωρ T hT a N hN0 hN
  have hφ : Summable fun k => f (P.als h ω k) *
      ‖(starRingEnd ℂ) (trigPoly T a (WithLp.toLp 2 (P.als h ω k)))‖ ^ 2 := by
    simpa only [Complex.norm_conj] using hsum
  refine (P.alias_christoffel hs (fun k => (hf _).le) _ hφ y).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (P.quad_G_re_nonneg hs (fun k => (hf _).le) y)
  simpa only [Complex.norm_conj] using hle

/-- **The matrix Christoffel bound everywhere** (`K_T ≤ CG_h⁻¹` at every `ω`, `0 < h ≤ 1`):
`|Σ_qf(ω_q)φ_q\bar z_q(y)|² ≤ C₀N·y^*G_hy` for `φ_q = \bar p(ω_q)`, `∫|p|²f ≤ N`, `C₀` depending only on `D`, `C_F`,
`M` and the pattern. -/
theorem matrix_christoffel_all {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (f : (Fin d → ℝ) → ℝ), (∀ x, 0 < f x) → Measurable (fun x : E => f (WithLp.ofLp x)) →
      (∀ ω ζ : E, f (WithLp.ofLp ω) ≤ CF * (1 + ‖ζ‖) ^ M * f (WithLp.ofLp (ω - ζ))) →
      ∀ h, 0 < h → h ≤ 1 → ∀ ω : Fin d → ℝ, Summable (fun k => f (P.als h ω k)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D) → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N →
      wnorm (fun x => f (WithLp.ofLp x)) (trigPoly T a) ≤ ENNReal.ofReal N → ∀ y : Fin p → ℂ,
      ‖∑' k, (f (P.als h ω k) : ℂ) * ((starRingEnd ℂ) (trigPoly T a (WithLp.toLp 2 (P.als h ω k))) *
        (starRingEnd ℂ) (P.zq h ω k y))‖ ^ 2 ≤ (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re * (C₀ * N) := by
  obtain ⟨⟨C₀, hC₀, H⟩, -⟩ := P.christoffel_alias_periodic hD hD0 CF M hCF
  refine ⟨C₀, hC₀, fun f hf hfm hratio h hh hh1 ω hs T hT a N hN0 hN y => ?_⟩
  obtain ⟨hsum, hle⟩ := H h hh hh1 (fun x => f (WithLp.ofLp x)) (fun x => hf _) hfm hratio T hT
    (WithLp.toLp 2 ω) a N hN0 hN
  simp only [← P.toLp_als, WithLp.ofLp_toLp] at hsum hle
  have hφ : Summable fun k => f (P.als h ω k) *
      ‖(starRingEnd ℂ) (trigPoly T a (WithLp.toLp 2 (P.als h ω k)))‖ ^ 2 := by
    simpa only [Complex.norm_conj] using hsum
  refine (P.alias_christoffel hs (fun k => (hf _).le) _ hφ y).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (P.quad_G_re_nonneg hs (fun k => (hf _).le) y)
  simpa only [Complex.norm_conj] using hle

end PerPattern

/-! ### The Bessel step: from the bound for each `φ ∈ V` to `K_T ≤ cG_h⁻¹` -/

/-- **Duality for a finite family of functionals**: if `|Σ_iβ_iℓ_i|² ≤ A Σ_i|β_i|²` for all `β`, then
`Σ_i|ℓ_i|² ≤ A` (take `β = \bar ℓ`). With `ℓ_i = y^*G_hc_i` for an orthonormal basis `(φ_i)` of `V`, this is
`Σ_i|y^*G_hc_i|² ≤ A` from `|y^*G_hc_φ|² ≤ A‖φ‖²` for every `φ ∈ V`. -/
theorem sum_normSq_le_of_dual {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ β : ι → ℂ, ‖∑ i, β i * ℓ i‖ ^ 2 ≤ A * ∑ i, ‖β i‖ ^ 2) : ∑ i, ‖ℓ i‖ ^ 2 ≤ A := by
  set S := ∑ i, ‖ℓ i‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i, (starRingEnd ℂ) (ℓ i) * ℓ i = (S : ℂ) := by
    simp only [S, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h1 := h fun i => (starRingEnd ℂ) (ℓ i)
  simp only [e, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hS0] at h1
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hA
  · have : S * S ≤ A * S := by nlinarith
    exact le_of_mul_le_mul_right this hpos

section Herm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reproducing-kernel matrix `K = Σ_ic_ic_i^*`. -/
def kerMat {ι : Type*} [Fintype ι] (c : ι → n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun r s => ∑ i, c i r * (starRingEnd ℂ) (c i s)

lemma quad_kerMat {ι : Type*} [Fintype ι] (c : ι → n → ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (kerMat c *ᵥ x) = ((∑ i, ‖star (c i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  have e1 : star x ⬝ᵥ (kerMat c *ᵥ x) =
      ∑ i, (starRingEnd ℂ) (star (c i) ⬝ᵥ x) * (star (c i) ⬝ᵥ x) := by
    simp only [kerMat, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [e1]
  push_cast
  exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _

/-- For Hermitian `G`, `\overline{u^*Gv} = v^*Gu`. -/
lemma conj_form {G : Matrix n n ℂ} (hG : G.IsHermitian) (u v : n → ℂ) :
    (starRingEnd ℂ) (star u ⬝ᵥ (G *ᵥ v)) = star v ⬝ᵥ (G *ᵥ u) := by
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hG.apply i j, RCLike.star_def]
  ring

/-- **The matrix Christoffel bound `K_T ≤ cG⁻¹` from the bound for each `φ ∈ V`** (l.459-461): for `G ≻ 0` and fibres
`c_i` of an orthonormal basis, if `|y^*G(Σ_iβ_ic_i)|² ≤ c·y^*Gy·Σ_i|β_i|²` for all `y`, `β` (i.e.
`|y^*G_hc_φ|² ≤ c·y^*G_hy·‖φ‖²` for every `φ = Σβ_iφ_i ∈ V`), then `x^*K_Tx ≤ c·x^*G⁻¹x`, `K_T = Σ_ic_ic_i^*`. -/
theorem kerMat_le_of_christoffel {ι : Type*} [Fintype ι] {G : Matrix n n ℂ} (hG : G.PosDef) (c : ι → n → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (y : n → ℂ) (β : ι → ℂ), ‖star y ⬝ᵥ (G *ᵥ ∑ i, β i • c i)‖ ^ 2 ≤
      C * (star y ⬝ᵥ (G *ᵥ y)).re * ∑ i, ‖β i‖ ^ 2) (x : n → ℂ) :
    (star x ⬝ᵥ (kerMat c *ᵥ x)).re ≤ C * (star x ⬝ᵥ (G⁻¹ *ᵥ x)).re := by
  refine loewner_of_quad hG (fun y => ?_) x
  rw [quad_kerMat, Complex.ofReal_re]
  have hQ : 0 ≤ (star y ⬝ᵥ (G *ᵥ y)).re := by
    by_cases hy : y = 0
    · simp [hy]
    · exact (Complex.pos_iff.1 (hG.dotProduct_mulVec_pos hy)).1.le
  refine sum_normSq_le_of_dual (fun i => star (c i) ⬝ᵥ (G *ᵥ y)) (mul_nonneg hC hQ) fun β => ?_
  have e : ∀ i, ‖star (c i) ⬝ᵥ (G *ᵥ y)‖ = ‖star y ⬝ᵥ (G *ᵥ c i)‖ := by
    intro i
    rw [← Complex.norm_conj, conj_form hG.isHermitian]
  have e2 : ‖∑ i, β i * (star (c i) ⬝ᵥ (G *ᵥ y))‖ =
      ‖star y ⬝ᵥ (G *ᵥ ∑ i, (starRingEnd ℂ) (β i) • c i)‖ := by
    rw [← Complex.norm_conj]
    congr 1
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_form hG.isHermitian]
  rw [e2]
  refine (h y _).trans (le_of_eq ?_)
  simp only [Complex.norm_conj]

/-- **The upper-bound trace inequality from the matrix Christoffel bound** (l.459-466): with `K_T = Σ_ic_ic_i^*` and
the bound for each `φ ∈ V`, `Re tr(MG⁻¹MK_T) ≤ C Re tr{(G⁻¹M)²}` for Hermitian `M` (`trace_le_of_loewner`). -/
theorem trace_kerMat_le {ι : Type*} [Fintype ι] {G M : Matrix n n ℂ} (hG : G.PosDef) (hM : M.IsHermitian)
    (c : ι → n → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (y : n → ℂ) (β : ι → ℂ), ‖star y ⬝ᵥ (G *ᵥ ∑ i, β i • c i)‖ ^ 2 ≤
      C * (star y ⬝ᵥ (G *ᵥ y)).re * ∑ i, ‖β i‖ ^ 2) :
    (M * G⁻¹ * M * kerMat c).trace.re ≤ C * (G⁻¹ * M * G⁻¹ * M).trace.re :=
  trace_le_of_loewner hG hM (kerMat_le_of_christoffel hG c hC h)

end Herm

end MLEJets.Periodic
