import MLEJets.Bridge.P1CorVerifyPeriodicFibre
import GaussianLean.Traces.GramChristoffel

/-!
# `cor:verify`(b), periodic designs, part 7: the Christoffel hypothesis for the design fibres

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *upper bound* (l.458-466): for `φ = Σ_ju_je_{t_j}` (design
points `t_j = h(x_{r_j} + Bλ_j)`), `y^*G_h(Σ_ju_jc_j) = Σ_qf(ω_q)\bar p(ω_q)\bar z_q(y)` with
`p = Σ_j\bar u_je^{i⟨t_j,·⟩}`, and `‖p‖²_f = u^*Σu`; the matrix Christoffel bounds then give the hypothesis of
`trace_fibreKer_le`.

General:
* `GaussianLean.Christoffel.trigPoly_of_family`: `Σ_jw_je^{i⟨x_j,·⟩}` is a `trigPoly` on `T = {x_j}`
  (repeated points allowed);
* `GaussianLean.Christoffel.wnorm_trig_eq`: for even integrable `F ≥ 0`, `‖Σ_jw_je^{i⟨x_j,·⟩}‖²_F =
  Σ_{jk}Re(w_j\bar w_k)Σ_{jk}` (from `integral_norm_sq_trig`);
* `GaussianLean.Christoffel.re_quad_specCov`: `Re(u^*Σu) = Σ_{jk}Re(\bar u_ju_k)Σ_{jk}` for real `Σ`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* `cf_wv`: `Σ_s(c_t)_s\bar w_{q,s} = \overline{e^{i⟨t,ω_q⟩}}` (the phase `e^{2πiλ·q}` is `1`);
* **`form_G_cf`**: `y^*G_h(Σ_ju_jc_j) = Σ_qf(ω_q)\bar p(ω_q)\bar z_q(y)`;
* **`cf_christoffel_all`**, **`cf_christoffel_far`**: the hypothesis `hchr` of `trace_fibreKer_le` for `c = cf`,
  `Σ = specCov`, with `C = C₀` at every `ω`, and `C = (1+ε)|D̄|(2π)^{-d}` on the cell for `|ω| ≥ ρ`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Matrix Complex
open scoped RealInnerProductSpace ENNReal ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- A finite family of exponentials is a trigonometric polynomial on the set of its frequencies. -/
lemma trigPoly_of_family [DecidableEq V] (x : Fin n → V) (w : Fin n → ℂ) :
    ∃ (T : Finset V) (a : V → ℂ), (∀ t ∈ T, ∃ j, t = x j) ∧
      ∀ ω, trigPoly T a ω = ∑ j, w j * wave (x j) ω := by
  refine ⟨Finset.univ.image x, fun t => ∑ j ∈ Finset.univ.filter (fun j => x j = t), w j, fun t ht => ?_,
    fun ω => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ht; exact ⟨j, hj.symm⟩
  · rw [trigPoly]
    simp only [Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.univ.image x)
      (fun j _ => Finset.mem_image_of_mem x (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]

/-- `‖Σ_jw_je^{i⟨x_j,·⟩}‖²_F = Σ_{jk}Re(w_j\bar w_k)Σ_{jk}` for even integrable `F ≥ 0`. -/
lemma wnorm_trig_eq {d : ℕ} {F : Freq d → ℝ} (hF : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) (hFe : ∀ ω, F (-ω) = F ω)
    (w : Fin n → ℂ) (x : Fin n → Freq d) :
    wnorm F (fun ω => ∑ j, w j * wave (x j) ω) =
      ENNReal.ofReal (∑ j, ∑ k, (w j * conj (w k)).re * specCov volume x F j k) := by
  have hc : Continuous fun ω => ∑ j, w j * wave (x j) ω :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_wave _)
  have hb : ∀ ω, ‖‖∑ j, w j * wave (x j) ω‖ ^ 2‖ ≤ (∑ j, ‖w j‖) ^ 2 := by
    intro ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_wave, mul_one]
  have hi : Integrable fun ω => F ω * ‖∑ j, w j * wave (x j) ω‖ ^ 2 :=
    hF.mul_bdd (c := (∑ j, ‖w j‖) ^ 2) ((hc.norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall hb)
  rw [← integral_norm_sq_trig hF hFe w x, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun ω => mul_nonneg (hF0 ω) (sq_nonneg _)), wnorm]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_mul (hF0 ω), mul_comm, ENNReal.ofReal_pow (norm_nonneg _), _root_.ofReal_norm]

/-- `Re(u^*Σu) = Σ_{jk}Re(\bar u_ju_k)Σ_{jk}` for a real matrix `Σ`. -/
lemma re_quad_real (S : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    (star u ⬝ᵥ (S.map (↑) *ᵥ u)).re = ∑ j, ∑ k, (conj (u j) * conj (conj (u k))).re * S j k := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, map_apply, Pi.star_apply, RCLike.star_def,
    Complex.conj_conj]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm]

end GaussianLean.Christoffel

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Christoffel Module
open scoped ENNReal ComplexOrder

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace PerPattern

variable (P : PerPattern d p)

/-- `Σ_s(c_t)_s\bar w_{q,s} = \overline{e^{i⟨t,ω_q⟩}}` for `t = h(x_r + Bλ)`. -/
lemma cf_wv {h : ℝ} (hh : h ≠ 0) (r : Fin p) (lam : Fin d → ℤ) (ω : Fin d → ℝ) (k : Fin d → ℤ) :
    ∑ s, P.cf h r lam ω s * (starRingEnd ℂ) (P.wv h ω k s) =
      (starRingEnd ℂ) (wave (WithLp.toLp 2 (P.tpt h r lam) : E) (WithLp.toLp 2 (P.als h ω k))) := by
  classical
  have e1 : ∑ s, P.cf h r lam ω s * (starRingEnd ℂ) (P.wv h ω k s) =
      Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((P.als h ω k ⬝ᵥ (h • P.x r) : ℝ) : ℂ))) := by
    rw [Finset.sum_eq_single r (fun s _ hs => by simp [cf, Pi.single_apply, hs]) (by simp)]
    simp only [cf, Pi.single_eq_same, wv, conj_exp_I]
  set n : ℤ := ∑ i, lam i * k i
  have hθ : P.tpt h r lam ⬝ᵥ P.als h ω k = P.als h ω k ⬝ᵥ (h • P.x r) + ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) +
      2 * π * (n : ℝ) := by
    have hB := P.B_dot_dual lam k
    simp only [tpt, als, smul_add, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hB]
    rw [dotProduct_comm (P.x r) ω, dotProduct_comm (P.x r) (P.dual k), dotProduct_comm (P.B *ᵥ intVec lam) ω]
    field_simp
    ring
  have h1 : Complex.exp ((-n : ℤ) * (2 * π * Complex.I)) = 1 := Complex.exp_int_mul_two_pi_mul_I (-n)
  push_cast at h1
  rw [e1, wave, ← Complex.exp_conj, inner_toLp_dot, hθ, ← Complex.exp_add]
  have e : (starRingEnd ℂ) (((P.als h ω k ⬝ᵥ (h • P.x r) + ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) +
      2 * π * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ intVec lam)) : ℝ) : ℂ)) +
        -(Complex.I * ((P.als h ω k ⬝ᵥ (h • P.x r) : ℝ) : ℂ))) + (-n) * (2 * π * Complex.I) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, Complex.exp_add _ ((-n : ℂ) * _), h1, mul_one]

/-- **The fibre form of `y^*G_hc_φ`** for `φ = Σ_ju_je_{t_j}`: `y^*G_h(Σ_ju_jc_j) = Σ_qf(ω_q)\bar p(ω_q)\bar z_q(y)`,
`p = Σ_j\bar u_je^{i⟨t_j,·⟩}`. -/
theorem form_G_cf {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => f (P.als h ω k)) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (y : Fin p → ℂ) (u : Fin n → ℂ) :
    star y ⬝ᵥ (P.G h f ω *ᵥ ∑ j, u j • P.cf h (r j) (lam j) ω) =
      ∑' k, (f (P.als h ω k) : ℂ) * ((starRingEnd ℂ) (∑ j, (starRingEnd ℂ) (u j) *
        wave (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E) (WithLp.toLp 2 (P.als h ω k))) *
          (starRingEnd ℂ) (P.zq h ω k y)) := by
  rw [P.fibre_repr hs]
  refine tsum_congr fun k => ?_
  congr 2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, map_sum, map_mul,
    Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← P.cf_wv hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The `L²(f)` norm of the design polynomial: `‖p‖²_f = Re(u^*Σu)`, `p = Σ_j\bar u_je^{i⟨t_j,·⟩}`. -/
lemma wnorm_design {f : (Fin d → ℝ) → ℝ} (hfi : Integrable fun x : E => f (WithLp.ofLp x))
    (hf0 : ∀ x, 0 ≤ f x) (hfe : ∀ x, f (-x) = f x) {n : ℕ} (x : Fin n → E) (u : Fin n → ℂ) :
    wnorm (fun x => f (WithLp.ofLp x)) (fun ω => ∑ j, (starRingEnd ℂ) (u j) * wave (x j) ω) =
      ENNReal.ofReal (star u ⬝ᵥ ((specCov volume x fun ω => f (WithLp.ofLp ω)).map (↑) *ᵥ u)).re ∧
    0 ≤ (star u ⬝ᵥ ((specCov volume x fun ω => f (WithLp.ofLp ω)).map (↑) *ᵥ u)).re := by
  have hFe : ∀ ω : E, f (WithLp.ofLp (-ω)) = f (WithLp.ofLp ω) := fun ω => by
    rw [WithLp.ofLp_neg, hfe]
  rw [re_quad_real, ← integral_norm_sq_trig hfi hFe]
  refine ⟨?_, integral_nonneg fun ω => mul_nonneg (hf0 _) (sq_nonneg _)⟩
  rw [integral_norm_sq_trig hfi hFe]
  exact wnorm_trig_eq hfi (fun _ => hf0 _) hFe _ x

/-- **The Christoffel hypothesis for the design fibres, everywhere**: `|y^*G_h(Σ_ju_jc_j)|² ≤ C₀·y^*G_hy·u^*Σu`
(`Σ` the design Gram matrix of `f`) at every `ω`, for design points in a bounded `D`, `0 < h ≤ 1`. This is the
hypothesis `hchr` of `trace_fibreKer_le` with `C = C₀`. -/
theorem cf_christoffel_all {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (f : (Fin d → ℝ) → ℝ), (∀ x, 0 < f x) → Measurable (fun x : E => f (WithLp.ofLp x)) →
      (∀ ω ζ : E, f (WithLp.ofLp ω) ≤ CF * (1 + ‖ζ‖) ^ M * f (WithLp.ofLp (ω - ζ))) →
      Integrable (fun x : E => f (WithLp.ofLp x)) → (∀ x, f (-x) = f x) →
      ∀ h, 0 < h → h ≤ 1 → ∀ {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ j, (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E) ∈ D) →
      ∀ ω : Fin d → ℝ, Summable (fun k => f (P.als h ω k)) → ∀ (y : Fin p → ℂ) (u : Fin n → ℂ),
      ‖star y ⬝ᵥ (P.G h f ω *ᵥ ∑ j, u j • P.cf h (r j) (lam j) ω)‖ ^ 2 ≤
        C₀ * (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re *
          (star u ⬝ᵥ ((specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
            fun ω => f (WithLp.ofLp ω)).map (↑) *ᵥ u)).re := by
  classical
  obtain ⟨C₀, hC₀, H⟩ := P.matrix_christoffel_all hD hD0 CF M hCF
  refine ⟨C₀, hC₀, fun f hf hfm hratio hfi hfe h hh hh1 n r lam hDx ω hs y u => ?_⟩
  set x : Fin n → E := fun j => WithLp.toLp 2 (P.tpt h (r j) (lam j))
  obtain ⟨T, a, hT, ha⟩ := trigPoly_of_family x fun j => (starRingEnd ℂ) (u j)
  obtain ⟨hw, hN0⟩ := wnorm_design hfi (fun z => (hf z).le) hfe x u
  have hTa : trigPoly T a = fun ω => ∑ j, (starRingEnd ℂ) (u j) * wave (x j) ω := funext ha
  have hTD : ∀ t ∈ T, t ∈ D := fun t ht => by obtain ⟨j, rfl⟩ := hT t ht; exact hDx j
  have := H f hf hfm hratio h hh hh1 ω hs T hTD a _ hN0 (by rw [hTa, hw]) y
  rw [P.form_G_cf hh.ne' hs]
  simp only [hTa] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- **The Christoffel hypothesis for the design fibres away from the origin**: on the cell, for `|ω| ≥ ρ`,
`|y^*G_h(Σ_ju_jc_j)|² ≤ (1+ε)|D̄|(2π)^{-d}·y^*G_hy·u^*Σu`. -/
theorem cf_christoffel_far {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) (f : (Fin d → ℝ) → ℝ) (hf : ∀ x, 0 < f x)
    (hfm : Measurable fun x : E => f (WithLp.ofLp x))
    (hratio : ∀ ω ζ : E, f (WithLp.ofLp ω) ≤ CF * (1 + ‖ζ‖) ^ M * f (WithLp.ofLp (ω - ζ)))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      f (WithLp.ofLp ξ) ≤ (1 + η) * f (WithLp.ofLp (ξ - ζ)))
    (hfi : Integrable fun x : E => f (WithLp.ofLp x)) (hfe : ∀ x, f (-x) = f x) :
    ∀ ε > 0, ∃ ρ R : ℝ, 0 ≤ R ∧ ∀ h, 0 < h → h ≤ 1 → R < π / (h * √(frob P.Bᵀ)) →
      ∀ {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ),
      (∀ j, (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E) ∈ D) →
      ∀ ω ∈ P.cell h, ρ ≤ ‖(WithLp.toLp 2 ω : E)‖ → Summable (fun k => f (P.als h ω k)) →
      ∀ (y : Fin p → ℂ) (u : Fin n → ℂ),
      ‖star y ⬝ᵥ (P.G h f ω *ᵥ ∑ j, u j • P.cf h (r j) (lam j) ω)‖ ^ 2 ≤
        (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) *
          (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re *
          (star u ⬝ᵥ ((specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
            fun ω => f (WithLp.ofLp ω)).map (↑) *ᵥ u)).re := by
  classical
  intro ε hε
  obtain ⟨ρ, R, hR, H⟩ := P.matrix_christoffel_far hD hD0 CF M hCF f hf hfm hratio hslow ε hε
  refine ⟨ρ, R, hR, fun h hh hh1 hRh n r lam hDx ω hω hωρ hs y u => ?_⟩
  set x : Fin n → E := fun j => WithLp.toLp 2 (P.tpt h (r j) (lam j))
  obtain ⟨T, a, hT, ha⟩ := trigPoly_of_family x fun j => (starRingEnd ℂ) (u j)
  obtain ⟨hw, hN0⟩ := wnorm_design hfi (fun z => (hf z).le) hfe x u
  have hTa : trigPoly T a = fun ω => ∑ j, (starRingEnd ℂ) (u j) * wave (x j) ω := funext ha
  have hTD : ∀ t ∈ T, t ∈ D := fun t ht => by obtain ⟨j, rfl⟩ := hT t ht; exact hDx j
  have := H h hh hh1 hRh ω hω hωρ hs T hTD a _ hN0 (by rw [hTa, hw]) y
  rw [P.form_G_cf hh.ne' hs]
  simp only [hTa] at this
  refine this.trans (le_of_eq ?_)
  ring

end PerPattern

end MLEJets.Periodic
