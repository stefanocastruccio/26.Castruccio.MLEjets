import MLEJets.Bridge.P2NlMass
import GaussianLean.Traces.NoisyBasisTrace

/-!
# `thm:part2`(a)(i), jet part, on the concrete Part 2 model with measurement error

Paper: `sections/part2.tex` (`thm:part2`(a)(i)), supplement `lem:gdhs`(a), `eq:tr-noisyk`, `lem:nlmass`.

On the concrete noisy model `P2CovData` with the paper's conditions `P2NlMassHyp`, for a jet coordinate `a ≠ e`
with score symbol `s_a = Δₙₐ⁻¹∂_{u_a}f/f₀`:

* `P2CovData.whitenSqrt`: the whitening `W = Σₙ(0,η₀)^{1/2}` (`WWᵀ = Σ[f₀] + σ²I`), so no whitening is assumed;
* `P2CovData.dSig_whiten_eq_l2Mat`: `W⁻¹Σ'ₐW⁻ᵀ = Π(s_a ⊕ 0)Π` in the noisy basis `noisyBasisN`;
* `P2CovData.info_jet_le_integral`: `I_{n,aa} ≤ ½∫ s_a² dμ^ε_T` (`μ^ε_T = k^ε_Tf₀ dω`; trace link
  `hs_l2Mat_noisyBasisN`);
* **`P2CovData.info_jet_le`**: `I_{n,aa} ≤ C ∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}` for every design (`lem:nlmass` applied to
  `s_a²`). Hence the orders of `thm:part2`(a)(i): `N_n^d` for `γ_a = 0`, `N_n^{d-2γ_a}` for `2γ_a < d`, and
  `log N_n` at the boundary order `2γ_a = d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Module
open GaussianLean.L2Noisy GaussianLean.L2Compression MLEJets.NlMass
open scoped ENNReal MatrixOrder

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- The whitening `W = Σₙ(0,η₀)^{1/2}`. -/
def whitenSqrt (C : P2CovData q r d) (n : ℕ) : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ :=
  CFC.sqrt (C.Sig n 0 C.η0)

lemma whitenSqrt_unit (n : ℕ) : IsUnit (C.whitenSqrt n).det := by
  unfold whitenSqrt; exact isUnit_det_sqrt (C.Sig_pd n 0 C.η0)

lemma whitenSqrt_eq (H : C.P2NlMassHyp) (n : ℕ) :
    C.whitenSqrt n * (C.whitenSqrt n)ᵀ = specCov volume (C.x n) H.f0 + C.σ0sq • 1 := by
  rw [whitenSqrt, transpose_sqrt, cfcSqrt_mul_cfcSqrt (C.Sig_pd n 0 C.η0), Sig_zero, Sf, H.F_zero n]

/-- The score symbol `s_a = Δₙₐ⁻¹∂_{u_a}f/f₀`. -/
def P2NlMassHyp.symbol (H : C.P2NlMassHyp) (n : ℕ) (a : Fin q) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (C.Δ n a)⁻¹ * C.dF n C.η0 a ω / H.f0 ω

lemma P2NlMassHyp.symbol_meas (H : C.P2NlMassHyp) (n : ℕ) (a : Fin q) : Measurable (H.symbol n a) :=
  ((H.dF_meas' n a).const_mul _).div H.f0_meas

lemma P2NlMassHyp.symbol_le (H : C.P2NlMassHyp) (n : ℕ) {a : Fin q} (ha : a ≠ C.e) (ω : EuclideanSpace ℝ (Fin d)) :
    |H.symbol n a ω| ≤ H.Cs * (1 + ‖ω‖) ^ (-H.γ a) := by
  have hf := H.f0_pos ω
  have hΔ := C.Δ_pos n a
  rw [P2NlMassHyp.symbol, abs_div, abs_mul, abs_of_pos (inv_pos.2 hΔ), abs_of_pos hf, div_le_iff₀ hf,
    inv_mul_le_iff₀ hΔ, ← mul_assoc]
  exact H.symb n a ha ω

lemma P2NlMassHyp.symbol_bdd (H : C.P2NlMassHyp) (n : ℕ) {a : Fin q} (ha : a ≠ C.e) (ω : EuclideanSpace ℝ (Fin d)) :
    |H.symbol n a ω| ≤ H.Cs := by
  refine (H.symbol_le n ha ω).trans ?_
  have hw : (1 + ‖ω‖) ^ (-H.γ a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by
    have := norm_nonneg ω; linarith) (by linarith [H.γ_nonneg a])
  nlinarith [H.Cs_nonneg]

/-- **`W⁻¹Σ'ₐW⁻ᵀ = Π(s_a ⊕ 0)Π`** in the noisy whitened basis (`a ≠ e`). -/
theorem dSig_whiten_eq_l2Mat (H : C.P2NlMassHyp) (n : ℕ) {a : Fin q} (ha : a ≠ C.e) :
    (C.whitenSqrt n)⁻¹ * C.dSig n C.η0 a * (C.whitenSqrt n)⁻¹ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN H.f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
        (Sum.elim (fun p => H.symbol n a p.1) fun _ => 0) := by
  have hfi : Integrable H.f0 := H.F_zero 0 ▸ C.F_int 0 0 C.η0
  have hsf : (fun ω => H.symbol n a ω * H.f0 ω) = fun ω => (C.Δ n a)⁻¹ * C.dF n C.η0 a ω := by
    funext ω; rw [P2NlMassHyp.symbol]; have := (H.f0_pos ω).ne'; field_simp
  have hgw : Integrable (fun ω => H.symbol n a ω * H.f0 ω) :=
    hfi.bdd_mul (c := H.Cs) (H.symbol_meas n a).aestronglyMeasurable (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using H.symbol_bdd n ha ω)
  rw [l2Mat_noisyBasisN (fun ω => (H.f0_pos ω).le) H.f0_meas (H.symbol_meas n a).aestronglyMeasurable hgw
    (C.x n) _ C.σ0sq_pos.le 0, hsf, specCov_const_mul, dSig, ite_eq_right_iff.2 (fun h => absurd h ha), zero_smul, add_zero, zero_mul, zero_smul,
    add_zero]

/-- **`I_{n,aa} ≤ ½∫s_a² dμ^ε_T`** (`a ≠ e`, every design). -/
theorem info_jet_le_integral (A : P2Atoms q r C.K) (H : C.P2NlMassHyp) (n : ℕ) {a : Fin q} (ha : a ≠ C.e) :
    (C.toModel A).Info n 0 (C.toModel A).η0 a a ≤
      (∫ ω, H.symbol n a ω ^ 2 * gramDensEps volume (C.x n) H.f0 C.σ0sq ω) / 2 := by
  have hfi : Integrable H.f0 := H.F_zero 0 ▸ C.F_int 0 0 C.η0
  have hI := congrFun (congrFun ((C.isCovModel A).toP2IsCovAt.Info_eq n) a) a
  rw [hI, Matrix.of_apply]
  change ((C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 a * (C.Sig n 0 C.η0)⁻¹ * C.dSig n C.η0 a :
    Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ).trace / 2 ≤ _
  have hwh := inv_whiten_eq (C.whitenSqrt_unit n) (C.whitenSqrt_eq H n)
  have hwh' : (C.whitenSqrt n)⁻¹ * C.Sig n 0 C.η0 * (C.whitenSqrt n)⁻¹ᵀ = 1 := by
    rw [Sig_zero, Sf, H.F_zero n]; exact hwh
  rw [trace_whiten₂ hwh', dSig_whiten_eq_l2Mat H n ha]
  set L := l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN H.f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
    (Sum.elim (fun p => H.symbol n a p.1) fun _ => 0) with hL
  have hsymm : ∀ i l, L i l = L l i := fun i l => by
    simp only [hL, l2Mat, Matrix.of_apply]; congr 1; funext z; ring
  have htr : (L * L).trace = ∑ i, ∑ l, L i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsymm l i]
  have hhs := hs_l2Mat_noisyBasisN (μ := volume) H.f0_pos H.f0_meas hfi (C.x n) (C.whitenSqrt n)
    (C.whitenSqrt_unit n) C.σ0sq_pos (C.whitenSqrt_eq H n) (H.symbol_meas n a) (H.symbol_bdd n ha) 0
  rw [← hL] at hhs
  rw [htr]
  have : (0 : ℝ) ^ 2 * C.σ0sq * ((specCov volume (C.x n) H.f0 + C.σ0sq • (1 : Matrix _ _ ℝ))⁻¹).trace = 0 := by
    ring
  rw [this, add_zero] at hhs
  linarith

variable [Nontrivial (EuclideanSpace ℝ (Fin d))]

/-- **`thm:part2`(a)(i), jet part, on the concrete model, every design**: there is `C` (depending only on the
paper's constants) such that for every jet coordinate `a ≠ e` and every `n` with `Kₙ ≥ 1`,
`I_{n,aa} ≤ C ∫_{|ω|≤N_n}(1+|ω|)^{-2γ_a}`, `N_n = Kₙ^{1/(2β)}`. -/
theorem info_jet_le (A : P2Atoms q r C.K) (H : C.P2NlMassHyp) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ n, 1 ≤ C.K n → ∀ a, a ≠ C.e →
      (C.toModel A).Info n 0 (C.toModel A).η0 a a ≤
        Cc * (∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹),
          ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * H.γ a)))).toReal := by
  have hfi : Integrable H.f0 := H.F_zero 0 ▸ C.F_int 0 0 C.η0
  obtain ⟨C0, hC0, hL⟩ := lem_nlmass_paper H.D_bdd H.CF H.M H.CF_nonneg (Cf := H.Cf) C.σ0sq_pos H.dim_lt
  set d' := finrank ℝ (EuclideanSpace ℝ (Fin d))
  set vB := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvB : 0 ≤ vB := ENNReal.toReal_nonneg
  have hK0 : ∀ γ : ℝ, 0 ≤ γ → 0 ≤ nlmassK d' vB H.β γ := fun γ hγ => by
    unfold nlmassK
    have : 0 < 2 * H.β + γ - d' := by linarith [H.dim_lt]
    have : 0 ≤ (2 : ℝ) ^ γ / vB := div_nonneg (by positivity) hvB
    positivity
  have hterm : ∀ a, 0 ≤ H.Cs ^ 2 * nlmassK d' vB H.β (2 * H.γ a) := fun a =>
    mul_nonneg (sq_nonneg _) (hK0 _ (by linarith [H.γ_nonneg a]))
  have hsum0 : 0 ≤ ∑ a, H.Cs ^ 2 * nlmassK d' vB H.β (2 * H.γ a) := Finset.sum_nonneg fun a _ => hterm a
  refine ⟨C0 * (∑ a, H.Cs ^ 2 * nlmassK d' vB H.β (2 * H.γ a)) / 2, by positivity, fun n hn a ha => ?_⟩
  obtain ⟨-, -, h3⟩ := hL H.f0 H.f0_pos H.f0_even H.f0_meas hfi H.ratio H.decay (C.x n) (H.x_mem n) hn
  have hs2m : Measurable fun ω => H.symbol n a ω ^ 2 := (H.symbol_meas n a).pow_const 2
  have hs2b : ∀ ω, |H.symbol n a ω ^ 2| ≤ H.Cs ^ 2 * (1 + ‖ω‖) ^ (-(2 * H.γ a)) := fun ω => by
    have h1 := H.symbol_le n ha ω
    have hw0 : 0 ≤ (1 + ‖ω‖) ^ (-H.γ a) := by positivity
    rw [abs_pow, show -(2 * H.γ a) = -H.γ a + -H.γ a by ring,
      Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ω‖)]
    calc |H.symbol n a ω| ^ 2 ≤ (H.Cs * (1 + ‖ω‖) ^ (-H.γ a)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by ring
  have hb := h3 _ hs2m (by linarith [H.γ_nonneg a]) (sq_nonneg H.Cs) hs2b
  have hfin : (∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹),
      ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * H.γ a)))) ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := ((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹)).ne ?_
    calc _ ≤ ∫⁻ _ in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹), (1 : ℝ≥0∞) :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by
              have := norm_nonneg ω; linarith) (by linarith [H.γ_nonneg a]))
      _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ]
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC0 (sq_nonneg _))
    (hK0 _ (by linarith [H.γ_nonneg a])))] at hle
  -- the real integral against `k^ε_Tf₀` is the `μ^ε_T`-integral
  have hk0 := gramDensEps_nonneg (μ := volume) (C.x n) (fun ω => (H.f0_pos ω).le) hfi C.σ0sq_pos
  have hkm := measurable_gramDensEps (μ := volume) (C.x n) H.f0_meas C.σ0sq
  have hint : (∫ ω, H.symbol n a ω ^ 2 * gramDensEps volume (C.x n) H.f0 C.σ0sq ω) =
      (∫⁻ ω, ENNReal.ofReal |H.symbol n a ω ^ 2|
        ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume (C.x n) H.f0 C.σ0sq ω))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
      ((hs2m.mul hkm).aestronglyMeasurable), lintegral_withDensity_eq_lintegral_mul₀
      (f := fun ω => ENNReal.ofReal (gramDensEps volume (C.x n) H.f0 C.σ0sq ω))
      (ENNReal.measurable_ofReal.comp hkm).aemeasurable
      (g := fun ω => ENNReal.ofReal |H.symbol n a ω ^ 2|) (ENNReal.measurable_ofReal.comp hs2m.abs).aemeasurable]
    congr 1
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hk0 ω), mul_comm, abs_of_nonneg (sq_nonneg _)]
  have hI := info_jet_le_integral A H n ha
  rw [hint] at hI
  refine hI.trans ?_
  set J := (∫⁻ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (((C.K n : ℕ) : ℝ) ^ (2 * H.β)⁻¹),
    ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * H.γ a)))).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hsingle := Finset.single_le_sum (fun b _ => hterm b) (Finset.mem_univ a)
  calc _ ≤ C0 * H.Cs ^ 2 * nlmassK d' vB H.β (2 * H.γ a) * J / 2 := by linarith
    _ ≤ C0 * (∑ a, H.Cs ^ 2 * nlmassK d' vB H.β (2 * H.γ a)) / 2 * J := by
        have := mul_le_mul_of_nonneg_left hsingle hC0
        have := mul_le_mul_of_nonneg_right this hJ
        nlinarith

end P2CovData

end MLEJets.Bridge
