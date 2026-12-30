import MLEJets.Bridge.P1CorVerifyPeriodicBessel
import GaussianLean.Lattice.VoronoiTiling

/-!
# `cor:verify`(b), periodic designs, part 6: periodisation onto the Voronoi cell and the fibres of the design

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *fibre representation* (l.452-456): `‖φ‖² = ∫_{C_{h,Λ}}c^*G_hc`
by periodisation.

* `cellA h = (2π/h)B^{-⊤}`, `als_eq_lv`, **`cell_eq_vor`**: the cell `C_{h,Λ}` is the Voronoi cell
  `GaussianLean.Voronoi.Vor` of the lattice `(2π/h)Λ^*`;
* **`integral_periodise`**: `∫_{ℝ^d} F = ∫_{C_{h,Λ}} Σ_q F(ω_q)` for integrable `F` (from `integral_eq_vor`);
* `cf`: the fibre `c_t(ω) = e^{-iω·hBλ}e_r` of `e^{iω·t}`, `t = h(x_r + Bλ)`;
* `bil_single`, **`bil_G_cf`**: `Re(c_j^*G_h[f]c_k) = Σ_q cos(ω_q·(t_j - t_k))f(ω_q)` (the phases `e^{2πiq·Bλ}` are
  `1`);
* **`specCov_cell`**: the design Gram matrix of `f` is periodised:
  `Σ[f]_{jk} = ∫_{C_{h,Λ}} Re(c_j^*G_h[f]c_k)` (the hypothesis `hS`/`hSd` of `trace_le_integral_fibreKer`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean
open scoped ComplexOrder

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace PerPattern

variable (P : PerPattern d p)

/-- The lattice matrix `(2π/h)B^{-⊤}` of the dual lattice `(2π/h)Λ^*`. -/
def cellA (h : ℝ) : Matrix (Fin d) (Fin d) ℝ := (2 * π / h) • (P.Bᵀ)⁻¹

lemma als_eq_lv (h : ℝ) (ω : Fin d → ℝ) (k : Fin d → ℤ) : P.als h ω k = ω + Voronoi.lv (P.cellA h) k := by
  simp [als, dual, Voronoi.lv, cellA, smul_mulVec]

lemma cellA_det {h : ℝ} (hh : h ≠ 0) : (P.cellA h).det ≠ 0 := by
  rw [cellA, det_smul, det_nonsing_inv, det_transpose]
  have : (2 * π / h) ≠ 0 := div_ne_zero (by positivity) hh
  rw [Ring.inverse_eq_inv']
  exact mul_ne_zero (pow_ne_zero _ this) (inv_ne_zero P.B_det)

/-- **The cell is the Voronoi cell of `(2π/h)Λ^*`.** -/
lemma cell_eq_vor (h : ℝ) : P.cell h = Voronoi.Vor (P.cellA h) := by
  ext ω; simp only [cell, Voronoi.Vor, mem_ofPred_eq, als_eq_lv]

/-- **Periodisation onto the cell**: `∫_{ℝ^d} F = ∫_{C_{h,Λ}} Σ_q F(ω_q)`. -/
theorem integral_periodise {h : ℝ} (hh : h ≠ 0) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : (Fin d → ℝ) → E'} (hF : Integrable F) :
    ∫ ω, F ω = ∫ ω in P.cell h, ∑' k, F (P.als h ω k) := by
  rw [Voronoi.integral_eq_vor _ (P.cellA_det hh) hF, cell_eq_vor]
  simp only [als_eq_lv]

/-- The design point `t = h(x_r + Bλ)`. -/
def tpt (h : ℝ) (r : Fin p) (lam : Fin d → ℤ) : Fin d → ℝ := h • (P.x r + P.B *ᵥ intVec lam)

/-- **The fibre** `c_t(ω) = e^{-iω·hBλ}e_r` of `e^{iω·t}`, `t = h(x_r + Bλ)`. -/
def cf (h : ℝ) (r : Fin p) (lam : Fin d → ℤ) (ω : Fin d → ℝ) : Fin p → ℂ :=
  Pi.single r (Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) : ℝ) : ℂ))))

end PerPattern

lemma bil_single (X : Matrix (Fin p) (Fin p) ℂ) (r s : Fin p) (a b : ℂ) :
    bil X (Pi.single r a) (Pi.single s b) = ((starRingEnd ℂ) a * X r s * b).re := by
  classical
  simp only [bil, dotProduct, mulVec, Pi.star_apply, Pi.single_apply, RCLike.star_def, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite (starRingEnd ℂ), map_zero]
  rw [mul_assoc]

namespace PerPattern

variable (P : PerPattern d p)

lemma als_dot_sub {h : ℝ} (hh : h ≠ 0) (ω : Fin d → ℝ) (k : Fin d → ℤ) (r s : Fin p) (lam mu : Fin d → ℤ) :
    ∃ m : ℤ, P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu) =
      P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) + (ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) - ω ⬝ᵥ (h • (P.B *ᵥ intVec mu))) +
        2 * π * m := by
  refine ⟨(∑ i, lam i * k i : ℤ) - (∑ i, mu i * k i : ℤ), ?_⟩
  have e1 := P.B_dot_dual lam k
  have e2 := P.B_dot_dual mu k
  simp only [tpt, als, smul_sub, ← smul_add, add_dotProduct, dotProduct_add, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, add_sub_add_comm] at e1 e2 ⊢
  rw [dotProduct_comm (P.dual k) (P.B *ᵥ intVec lam), dotProduct_comm (P.dual k) (P.B *ᵥ intVec mu), e1, e2]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 400000 in
/-- **The fibre form of `G_h`**: `Re(c_j^*G_h[f]c_k) = Σ_q cos(ω_q·(t_j - t_k))f(ω_q)`. -/
theorem bil_G_cf {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => |f (P.als h ω k)|) (r s : Fin p) (lam mu : Fin d → ℤ) :
    bil (P.G h f ω) (P.cf h r lam ω) (P.cf h s mu ω) =
      ∑' k, Real.cos (P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu)) * f (P.als h ω k) := by
  rw [cf, cf, bil_single]
  set θ := ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) - ω ⬝ᵥ (h • (P.B *ᵥ intVec mu))
  have hph : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) : ℝ) : ℂ)))) *
      Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec mu)) : ℝ) : ℂ))) = Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [θ, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  have hsc : Summable fun k => (f (P.als h ω k) : ℂ) *
      Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)) := by
    refine Summable.of_norm (hs.congr fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have e : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) : ℝ) : ℂ)))) *
      P.G h f ω r s * Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec mu)) : ℝ) : ℂ))) =
      ∑' k, Complex.exp (Complex.I * θ) * ((f (P.als h ω k) : ℂ) *
        Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ))) := by
    have hG : P.G h f ω r s = ∑' k, (f (P.als h ω k) : ℂ) *
        Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)) := by
      simp only [G, Matrix.of_apply]
    rw [hG, mul_right_comm, hph, tsum_mul_left]
  rw [e, Complex.re_tsum (hsc.mul_left _)]
  refine tsum_congr fun k => ?_
  obtain ⟨m, hm⟩ := P.als_dot_sub hh ω k r s lam mu
  have hre : (Complex.exp (Complex.I * θ) * ((f (P.als h ω k) : ℂ) *
      Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)))).re =
      f (P.als h ω k) * Real.cos (θ + P.als h ω k ⬝ᵥ (h • (P.x r - P.x s))) := by
    rw [mul_left_comm, ← Complex.exp_add, ← mul_add, Complex.re_ofReal_mul, ← Complex.ofReal_add,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [hre, hm, mul_comm (f _)]
  rw [show P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) + θ + 2 * π * (m : ℝ) =
    (θ + P.als h ω k ⬝ᵥ (h • (P.x r - P.x s))) + (m : ℝ) * (2 * π) by ring, Real.cos_add_int_mul_two_pi]

/-- **The design Gram matrix is periodised** (`‖φ‖² = ∫_{C_{h,Λ}}c^*G_hc`): for the design points
`t_j = h(x_{r_j} + Bλ_j)`, `Σ[f]_{jk} = ∫_{C_{h,Λ}} Re(c_j^*G_h[f]c_k)`. -/
theorem specCov_cell {h : ℝ} (hh : h ≠ 0) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hF : ∀ y : Fin d → ℝ, Integrable fun v => Real.cos (v ⬝ᵥ y) * f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) (j k : Fin n) :
    GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
      (fun ω => f (WithLp.ofLp ω)) j k =
      ∫ ω in P.cell h, bil (P.G h f ω) (P.cf h (r j) (lam j) ω) (P.cf h (r k) (lam k) ω) := by
  simp only [GaussianLean.specCov, Matrix.of_apply]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have e : ∀ v : Fin d → ℝ, Real.cos (inner ℝ (WithLp.toLp 2 v : E)
      ((WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E) - WithLp.toLp 2 (P.tpt h (r k) (lam k)))) *
      f (WithLp.ofLp (WithLp.toLp 2 v : E)) = Real.cos (v ⬝ᵥ (P.tpt h (r j) (lam j) - P.tpt h (r k) (lam k))) * f v := by
    intro v
    rw [← WithLp.toLp_sub, inner_toLp_dot]
  simp only [e]
  rw [P.integral_periodise hh (hF _)]
  refine setIntegral_congr_fun (P.cell_measurable h) fun ω _ => ?_
  rw [P.bil_G_cf hh (hs ω)]

end PerPattern

end MLEJets.Periodic
