import MLEJets.Bridge.DensityTools_56f
import MLEJets.Bridge.DensityLevel_56f

/-!
# `prop:density`(a), the upper bound

Paper: `supp/part2.tex`, Proposition `prop:density`(a) and its proof.

* `BallCount_56f x r ϱ`: `limsup_n sup_{y∈ℝ^d} ν_n(B(y,r_n))/(n|B_{r_n}|) ≤ ϱ` (closed balls, locations with multiplicity).
* **`density_upper_56f`**: `ass:nlnondeg`, `D` bounded, `|∂D| = 0`, `|D| > 0`, `n` locations in `D` (repeats allowed), `N_nr_n → 0`
  and `BallCount_56f x r ϱ₊`: for every `θ > 0`, `vᵀI_nv ≤ (1+θ)vᵀĨ^{(ϱ₊)}_nv` for all large `n`, uniformly in `v`.
  All inputs of `P2_density_upper` are discharged (`tail_bound_56f`, `hhi_56f`, `hlo_56f`, `hSchur_gauss_56f`).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set Metric Module GaussianLean
open scoped ENNReal RealInnerProductSpace

namespace MLEJets.DensityR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`limsup_n sup_y ν_n(B(y,r_n))/(n|B_{r_n}|) ≤ ϱ`**, `ν_n` the counting measure of the locations with multiplicity. -/
def BallCount_56f {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) (r : ℕ → ℝ) (ϱ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y : E, (((Finset.univ.filter fun k => dist (x n k) y ≤ r n).card : ℕ) : ℝ) ≤
    (ϱ + ε) * (Kn n * volume.real (closedBall (0 : E) (r n)))

/-- `∫_{|ω|>N}(1+|ω|)^{-t} ≤ d|B₁|N^{d-t}/(t-d)`, real form. -/
lemma tail_bound_56f [Nontrivial E] {t N : ℝ} (ht : (d : ℝ) < t) (hN : 0 < N) :
    Integrable (fun ω : E => (1 + ‖ω‖) ^ (-t)) ∧ ∫ ω in {ω : E | N < ‖ω‖}, (1 + ‖ω‖) ^ (-t) ≤
      d * volume.real (ball (0 : E) 1) * (N ^ ((d : ℝ) - t) / (t - d)) := by
  have hfr : finrank ℝ E = d := finrank_euclideanSpace_fin
  have hi : Integrable fun ω : E => (1 + ‖ω‖) ^ (-t) := integrable_one_add_norm (by rw [hfr]; exact ht)
  refine ⟨hi, ?_⟩
  have h := lintegral_tail_rpow_le (volume : Measure E) (s := t) (by rw [hfr]; exact ht) hN
  rw [hfr] at h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) hi.aestronglyMeasurable.restrict]
  have h0 : 0 < t - d := by linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

end MLEJets.DensityR56f

namespace MLEJets.Bridge.P1ScoreLocal'

open GaussianLean.Skeleton MLEJets.DensCounterR56f MLEJets.DensityR56f GaussianLean.Christoffel GaussianLean.Taper

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The low part `s_v1{|ω| ≤ T}`. -/
def slo_56f (v : Fin q → ℝ) (T : ℝ) : E → ℝ := (closedBall (0 : E) T).indicator (P.sv_56f v)
/-- The high part `s_v1{|ω| > T}`. -/
def shi_56f (v : Fin q → ℝ) (T : ℝ) : E → ℝ := (closedBall (0 : E) T)ᶜ.indicator (P.sv_56f v)

lemma slo_add_shi_56f (v : Fin q → ℝ) (T : ℝ) (ω : E) : P.slo_56f v T ω + P.shi_56f v T ω = P.sv_56f v ω :=
  Set.indicator_self_add_compl_apply _ _ _

lemma slo_abs_le_56f (v : Fin q → ℝ) (T : ℝ) (ω : E) : |P.slo_56f v T ω| ≤ Real.sqrt (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) := by
  unfold slo_56f
  by_cases h : ω ∈ closedBall (0 : E) T
  · rw [Set.indicator_of_mem h]; exact P.abs_sv_le_56f v ω
  · rw [Set.indicator_of_notMem h, abs_zero]; exact Real.sqrt_nonneg _

lemma shi_abs_le_56f (v : Fin q → ℝ) (T : ℝ) (ω : E) : |P.shi_56f v T ω| ≤ Real.sqrt (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) := by
  unfold shi_56f
  by_cases h : ω ∈ (closedBall (0 : E) T)ᶜ
  · rw [Set.indicator_of_mem h]; exact P.abs_sv_le_56f v ω
  · rw [Set.indicator_of_notMem h, abs_zero]; exact Real.sqrt_nonneg _

lemma slo_meas_56f (v : Fin q → ℝ) (T : ℝ) : Measurable (P.slo_56f v T) :=
  (P.measurable_sv_56f v).indicator measurableSet_closedBall
lemma shi_meas_56f (v : Fin q → ℝ) (T : ℝ) : Measurable (P.shi_56f v T) :=
  (P.measurable_sv_56f v).indicator measurableSet_closedBall.compl

/-- `f` at the truth. -/
def f0_56f (ω : E) : ℝ := Real.exp (P.ℓ P.θ0 P.η0 ω)

lemma f0_pos_56f (ω : E) : 0 < P.f0_56f ω := Real.exp_pos _

lemma f0_int_56f (hd : 1 ≤ d) : Integrable P.f0_56f := P.integrable_f0_56f hd

lemma f0_meas_56f : Measurable P.f0_56f := Real.measurable_exp.comp (P.meas P.θ0 P.θ0_mem P.η0 P.η0_mem)

lemma mul_f0_int_56f (hd : 1 ≤ d) {s : E → ℝ} (hs : Measurable s) {C : ℝ} (hC : ∀ ω, |s ω| ≤ C) :
    Integrable fun ω => s ω * P.f0_56f ω :=
  (P.f0_int_56f hd).bdd_mul hs.aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-- `2vᵀI_nv = tr(Σ⁻¹MΣ⁻¹M)`, `M = M[s_vf]` split at the frequency `T` (`lem:tr-rep`). -/
theorem hrep_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) (n : ℕ) (v : Fin q → ℝ) (T : ℝ) :
    2 * (v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v)) =
      ((specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        (specCov volume (x n) (fun ω => P.slo_56f v T ω * P.f0_56f ω) +
          specCov volume (x n) (fun ω => P.shi_56f v T ω * P.f0_56f ω)) *
        (specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        (specCov volume (x n) (fun ω => P.slo_56f v T ω * P.f0_56f ω) +
          specCov volume (x n) (fun ω => P.shi_56f v T ω * P.f0_56f ω))).trace := by
  have hcos : ∀ (j k : Fin (Kn n)) {g : E → ℝ}, Integrable g →
      Integrable fun ω : E => Real.cos ⟪ω, x n j - x n k⟫ * g ω := fun j k g hg =>
    hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h1 : specCov volume (x n) (fun ω => P.slo_56f v T ω * P.f0_56f ω) +
      specCov volume (x n) (fun ω => P.shi_56f v T ω * P.f0_56f ω) =
      ∑ a, v a • P.rawDS_53x Kn x n (Fin.castSucc a) := by
    ext j k
    have hsa : ∀ a, Integrable fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.f0_56f ω := fun a =>
      P.mul_f0_int_56f hd (P.measD P.θ0 P.θ0_mem P.η0 P.η0_mem a) (C := P.Cℓ) fun ω =>
        abs_le_of_sq_le_sq (P.score_sq_le_local_56f a ω) P.Cℓ_nonneg
    simp only [Matrix.add_apply, specCov, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, rawDS_53x, rawDF_53x,
      Fin.castSucc_ne_last, dite_false, ite_false, zero_smul, add_zero, Fin.castPred_castSucc, smul_eq_mul]
    rw [← integral_add (hcos j k (P.mul_f0_int_56f hd (P.slo_meas_56f v T) (P.slo_abs_le_56f v T)))
      (hcos j k (P.mul_f0_int_56f hd (P.shi_meas_56f v T) (P.shi_abs_le_56f v T)))]
    simp_rw [← integral_const_mul]
    have hsum := integral_finsetSum (μ := (volume : Measure E)) (Finset.univ : Finset (Fin q))
      fun a _ => ((hcos j k (hsa a)).const_mul (v a))
    refine Eq.trans ?_ hsum
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_add, ← add_mul, P.slo_add_shi_56f, sv_56f, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by unfold f0_56f; ring
  rw [h1]
  have h2 := GaussianLean.quad_info_eq (P.S0_53x Kn x σ0sq n)⁻¹
    (fun a : Fin q => P.rawDS_53x Kn x n (Fin.castSucc a)) v
  have h3 : P.jetInfo_53x Kn x σ0sq n = Matrix.of fun a b =>
      ((P.S0_53x Kn x σ0sq n)⁻¹ * P.rawDS_53x Kn x n (Fin.castSucc a) *
        (P.S0_53x Kn x σ0sq n)⁻¹ * P.rawDS_53x Kn x n (Fin.castSucc b)).trace / 2 := rfl
  rw [h3, h2, mul_div_cancel₀ _ (two_ne_zero)]
  rfl

/-- **High frequencies**: `tr(Σ⁻¹M_hiΣ⁻¹M_hi) ≤ C B^{-(s-d)}∑_a v_a²N_n^{d-2γ_a}` for the split at `BN_n`, `n ≥ 1`. -/
theorem hhi_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ≥ (1 : ℝ), ∀ n : ℕ, 1 ≤ Kn n → ∀ v : Fin q → ℝ,
      ((specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.shi_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω) *
        (specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.shi_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω)).trace ≤
      C * B ^ (-(P.s - d)) * ∑ a, v a ^ 2 * ((Kn n : ℝ) ^ P.s⁻¹) ^ ((d : ℝ) - 2 * P.γ a) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hs := P.s_pos_56f hd
  have hsd : 0 < P.s - d := by linarith [P.s_gt]
  have hvB := vB_pos_56f d
  set vB := volume.real (ball (0 : E) 1)
  have hC0 : 0 < P.C0 := by
    have h1 := (Real.exp_pos (P.ℓ P.θ0 P.η0 0)).trans_le (P.hi 0)
    simpa using h1
  refine ⟨P.C0 / σ0sq * (q * P.Cℓ ^ 2) * (d * vB / (P.s - d)), by positivity, fun B hB n hn v => ?_⟩
  have hn' : (0 : ℝ) < Kn n := by exact_mod_cast hn
  set N := (Kn n : ℝ) ^ P.s⁻¹ with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn' _
  have hNs : N ^ P.s = Kn n := Real.rpow_inv_rpow hn'.le hs.ne'
  have hBN : 0 < B * N := by positivity
  refine (trace_bessel_noise_56f (x n) P.f0_pos_56f (P.f0_int_56f hd) (P.shi_meas_56f v _) (P.shi_abs_le_56f v _) hσ).trans ?_
  set A := {ω : E | B * N < ‖ω‖} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const measurable_norm
  have hAc : (closedBall (0 : E) (B * N))ᶜ = A := by ext ω; simp [A]
  have ht : ∀ a, (d : ℝ) < 2 * P.γ a + P.s := fun a => by linarith [P.γ_nonneg a, P.s_gt]
  set K := P.C0 / σ0sq * (q * P.Cℓ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set G : E → ℝ := fun ω => ∑ a, K * Kn n * v a ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a + P.s)) with hG
  have hGi : Integrable G := integrable_finsetSum _ fun a _ => (tail_bound_56f (ht a) hBN).1.const_mul _
  have hk0 := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (P.f0_pos_56f ω).le) (P.f0_int_56f hd) hσ
  have hpt : ∀ ω, P.shi_56f v (B * N) ω ^ 2 * gramDensEps volume (x n) P.f0_56f σ0sq ω ≤ A.indicator G ω := by
    intro ω
    unfold shi_56f; rw [hAc]
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have h1 := P.sv_sq_le_56f v ω
      have h2 := (gramDensEps_le_noise (x n) (fun ω => (P.f0_pos_56f ω).le) (P.f0_int_56f hd) hσ ω)
      have h3 : (Kn n : ℝ) * P.f0_56f ω / σ0sq ≤ Kn n * (P.C0 * (1 + ‖ω‖) ^ (-P.s)) / σ0sq := by
        have := P.hi ω; unfold f0_56f; gcongr
      have hw : 0 < 1 + ‖ω‖ := by positivity
      calc _ ≤ (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2 * (1 + ‖ω‖) ^ (-(2 * P.γ a))) *
            (Kn n * (P.C0 * (1 + ‖ω‖) ^ (-P.s)) / σ0sq) := mul_le_mul h1 (h2.trans h3) (hk0 ω) (by positivity)
        _ = G ω := by
          simp only [G, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [neg_add, Real.rpow_add hw, hK]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  calc ∫ ω, P.shi_56f v (B * N) ω ^ 2 * gramDensEps volume (x n) P.f0_56f σ0sq ω ≤ ∫ ω, A.indicator G ω :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω)) (hGi.indicator hAm)
          (Eventually.of_forall hpt)
    _ = ∑ a, K * Kn n * v a ^ 2 * ∫ ω in A, (1 + ‖ω‖) ^ (-(2 * P.γ a + P.s)) := by
        rw [integral_indicator hAm, integral_finsetSum _ fun a _ => ((tail_bound_56f (ht a) hBN).1.const_mul _).integrableOn]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ a, K * (d * vB / (P.s - d)) * B ^ (-(P.s - d)) * (v a ^ 2 * N ^ ((d : ℝ) - 2 * P.γ a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := (tail_bound_56f (ht a) hBN).2
        have hγ := P.γ_nonneg a
        have e1 : (B * N) ^ ((d : ℝ) - (2 * P.γ a + P.s)) =
            B ^ ((d : ℝ) - (2 * P.γ a + P.s)) * (N ^ ((d : ℝ) - 2 * P.γ a) * (Kn n : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by linarith) hN0.le, show (d : ℝ) - (2 * P.γ a + P.s) = ((d : ℝ) - 2 * P.γ a) + -P.s by ring,
            Real.rpow_add hN0, Real.rpow_neg hN0.le P.s, hNs]
        have e2 : B ^ ((d : ℝ) - (2 * P.γ a + P.s)) ≤ B ^ (-(P.s - d)) :=
          Real.rpow_le_rpow_of_exponent_le hB (by linarith)
        have e3 : (B * N) ^ ((d : ℝ) - (2 * P.γ a + P.s)) / (2 * P.γ a + P.s - d) ≤
            B ^ (-(P.s - d)) * (N ^ ((d : ℝ) - 2 * P.γ a) * (Kn n : ℝ)⁻¹) / (P.s - d) := by
          rw [e1]
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right e2 (by positivity)) hsd (by linarith)
        calc K * Kn n * v a ^ 2 * ∫ ω in A, (1 + ‖ω‖) ^ (-(2 * P.γ a + P.s)) ≤
              K * Kn n * v a ^ 2 * (d * vB * (B ^ (-(P.s - d)) * (N ^ ((d : ℝ) - 2 * P.γ a) * (Kn n : ℝ)⁻¹) / (P.s - d))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left e3 (by positivity))) (by positivity)
          _ = _ := by field_simp
    _ = _ := by rw [Finset.mul_sum]

/-- The level of the stationary noise. -/
def lamA_56f (σ0sq δ ϱ : ℝ) (d n : ℕ) : ℝ := (1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * n * ϱ))
/-- `Ω = AN_n`. -/
def OmA_56f (A : ℝ) (n : ℕ) : ℝ := A * (max (n : ℝ) 1) ^ P.s⁻¹
/-- `F = f + ψ_e`. -/
def Fe_56f (σ0sq δ ϱ A : ℝ) (n : ℕ) (ω : E) : ℝ :=
  P.f0_56f ω + (1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * n * ϱ)) * Real.exp (-(‖ω‖ ^ 2 / (2 * P.OmA_56f A n ^ 2)))

lemma one_le_OmA_56f (hd : 1 ≤ d) {A : ℝ} (hA : 1 ≤ A) (n : ℕ) : 1 ≤ P.OmA_56f A n :=
  one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow (le_max_right _ _) (inv_nonneg.2 (P.s_pos_56f hd).le))

lemma lam_nonneg_56f (hσ : 0 < σ0sq) {δ ϱ : ℝ} (hδ4 : δ < 1 / 4) (hϱ : 0 < ϱ) (n : ℕ) :
    0 ≤ (1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * n * ϱ)) := mul_nonneg (by linarith) (by positivity)

lemma C0_pos_56f : 0 < P.C0 := by
  have h1 := (Real.exp_pos (P.ℓ P.θ0 P.η0 0)).trans_le (P.hi 0)
  simpa using h1

lemma ratio0_56f (ω ζ : E) : P.f0_56f ω ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * P.f0_56f (ω - ζ) := by
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have h := (Dr.extend 1 one_pos).ratio0 ω ζ
  rw [P.ext_ell0_53x Dr one_pos, P.ext_ell0_53x Dr one_pos] at h
  exact h

lemma Fe_pos_56f (hσ : 0 < σ0sq) {δ ϱ : ℝ} (hδ4 : δ < 1 / 4) (hϱ : 0 < ϱ) (A : ℝ) (n : ℕ) (ω : E) :
    0 < P.Fe_56f σ0sq δ ϱ A n ω :=
  add_pos_of_pos_of_nonneg (P.f0_pos_56f ω) (mul_nonneg (lam_nonneg_56f hσ hδ4 hϱ n) (Real.exp_pos _).le)

lemma Fe_meas_56f (σ0sq δ ϱ A : ℝ) (n : ℕ) : Measurable (P.Fe_56f σ0sq δ ϱ A n) :=
  P.f0_meas_56f.add (by fun_prop)

lemma Fe_int_56f (hd : 1 ≤ d) (σ0sq δ ϱ : ℝ) {A : ℝ} (hA : 1 ≤ A) (n : ℕ) : Integrable (P.Fe_56f σ0sq δ ϱ A n) :=
  (P.f0_int_56f hd).add ((integrable_gauss_56f (lt_of_lt_of_le one_pos (P.one_le_OmA_56f hd hA n))).const_mul _)

/-- `a_nΩ_n^s` is bounded. -/
lemma lam_Om_56f (hd : 1 ≤ d) (hσ : 0 < σ0sq) {δ ϱ A : ℝ} (hδ4 : δ < 1 / 4) (hϱ : 0 < ϱ) (hA1 : 1 ≤ A) (n : ℕ) :
    (1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * n * ϱ)) * P.OmA_56f A n ^ P.s ≤
      (1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * ϱ)) * A ^ P.s := by
  have hs := P.s_pos_56f hd
  have h1δ : 0 ≤ 1 - δ := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]; positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : max (n : ℝ) 1 = n := max_eq_left (by exact_mod_cast hn)
    unfold OmA_56f
    rw [this, Real.mul_rpow (by linarith) (by positivity), Real.rpow_inv_rpow hn'.le hs.ne']
    refine le_of_eq ?_
    field_simp

/-- **`gd-lem:christ` for the family `F_n = f+ψ_e`**, constants independent of `n`. -/
theorem christ_family_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hnd : P.NlNondegAt_53x) {D : Set E}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0)
    {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) (hxD : ∀ n j, x n j ∈ D) {ϱ δ ε A : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hε : 0 < ε) (hA1 : 1 ≤ A) :
    ∃ C₀ ρ₁ : ℝ, 0 ≤ C₀ ∧ ∀ n ω,
      gramDensEps volume (x n) (P.Fe_56f σ0sq δ ϱ A (Kn n)) (δ / 2 * σ0sq) ω ≤ C₀ ∧
      (ρ₁ ≤ ‖ω‖ → gramDensEps volume (x n) (P.Fe_56f σ0sq δ ϱ A (Kn n)) (δ / 2 * σ0sq) ω ≤
        (1 + ε) * ((volume D).toReal / (2 * Real.pi) ^ d)) := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hs := P.s_pos_56f hd
  have hclD : volume (closure D) = volume D := measure_congr (closure_ae_eq_of_null_frontier hfr)
  have hlam0 := lam_nonneg_56f (d := d) hσ hδ4 hϱ
  have hΩ1 := P.one_le_OmA_56f hd hA1
  have hCa := P.lam_Om_56f hd hσ hδ4 hϱ hA1
  have hC0 := P.C0_pos_56f
  have hlo0 : ∀ ω : E, P.c0 * (1 + ‖ω‖) ^ (-P.s) ≤ P.f0_56f ω := P.lo
  obtain ⟨CF, hCF, hratio⟩ := ratio_add_gauss_56f P.c0_pos hs.le (div_nonneg hC0.le P.c0_pos.le) hlo0 P.ratio0_56f
    ((1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * ϱ)) * A ^ P.s)
  have hslow0 : ∀ R' η' : ℝ, 0 < η' → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R' →
      P.f0_56f ω ≤ (1 + η') * P.f0_56f (ω - ζ) := by
    intro R' η' hη'
    obtain ⟨ρ, hρ⟩ := hnd.1 R' η' hη'
    exact ⟨ρ, fun ω hω ζ hζ => by
      have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
  have hslow : SlowUnif (P.Fe_56f σ0sq δ ϱ A) := slowUnif_add_gauss_56f P.c0_pos hs.le hlo0 hslow0 _
    (fun n : ℕ => (1 - δ) * (σ0sq / ((2 * Real.pi) ^ d * n * ϱ))) (P.OmA_56f A) hlam0 hΩ1 hCa
  have hFpos := P.Fe_pos_56f hσ hδ4 hϱ A
  have hFm := P.Fe_meas_56f σ0sq δ ϱ A
  have hFe : ∀ n ω, P.Fe_56f σ0sq δ ϱ A n (-ω) = P.Fe_56f σ0sq δ ϱ A n ω := fun n ω => by
    unfold Fe_56f f0_56f
    rw [norm_neg, P.even P.θ0 P.θ0_mem P.η0 P.η0_mem]
  have hFr : ∀ n ω ζ, P.Fe_56f σ0sq δ ϱ A n ω ≤ CF * (1 + ‖ζ‖) ^ P.s * P.Fe_56f σ0sq δ ϱ A n (ω - ζ) := fun n ω ζ =>
    hratio _ (P.OmA_56f A n) (hlam0 n) (hΩ1 n) (hCa n) ω ζ
  obtain ⟨C₀, hC₀, hch⟩ := christDens_le hD CF P.s hCF
  obtain ⟨ρ₁, hρ₁⟩ := christDens_le_far_unif hD (by rw [hclD]; exact hvol) CF P.s hCF _ hFpos hFm hFr hslow ε hε
  rw [hclD, finrank_euclideanSpace_fin] at hρ₁
  refine ⟨C₀, ρ₁, hC₀, fun n ω => ?_⟩
  have hTm : ∀ t ∈ Finset.univ.image (x n), t ∈ D := fun t ht => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
  have hkc := gramDensEps_le_christDens (x n) (P.Fe_int_56f hd σ0sq δ ϱ hA1 (Kn n)) (fun ω => (hFpos (Kn n) ω).le) (hFe (Kn n))
    (by positivity : 0 < δ / 2 * σ0sq) ω
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hC₀).1 (hkc.trans (hch _ (hFpos (Kn n)) (hFm (Kn n)) (hFr (Kn n)) _ hTm ω)),
    fun hω => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hkc.trans (hρ₁ (Kn n) _ hTm ω hω))⟩

/-- `f/F ≤ (1-2δ)⁻¹φ_ϱ` on `|ω| ≤ BN_n`, for `A ≥ max{1, B²/δ}`. -/
lemma frac_le_56f (hσ : 0 < σ0sq) {ϱ δ B A : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hA1 : 1 ≤ A)
    (hA2 : B ^ 2 / δ ≤ A) {n : ℕ} (hn : 1 ≤ n) {ω : E} (hω : ‖ω‖ ≤ B * (n : ℝ) ^ P.s⁻¹) :
    P.f0_56f ω / P.Fe_56f σ0sq δ ϱ A n ω ≤ 1 / (1 - 2 * δ) * P.locFrac_56f σ0sq n ϱ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h12 : 0 < 1 - 2 * δ := by linarith
  have hAe : 1 - 2 * δ ≤ (1 - δ) * Real.exp (-(B ^ 2 / (2 * A ^ 2))) := by
    have h1 : B ^ 2 / (2 * A ^ 2) ≤ δ := by
      rw [div_le_iff₀ hδ] at hA2
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hA1 (by positivity : 0 ≤ A * δ)]
    have h2 := Real.add_one_le_exp (-(B ^ 2 / (2 * A ^ 2)))
    nlinarith
  set τ := σ0sq / ((2 * Real.pi) ^ d * n * ϱ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hN0 : 0 < (n : ℝ) ^ P.s⁻¹ := Real.rpow_pos_of_pos hn' _
  have h1 : ‖ω‖ ^ 2 / (2 * P.OmA_56f A n ^ 2) ≤ B ^ 2 / (2 * A ^ 2) := by
    have hΩe : P.OmA_56f A n = A * (n : ℝ) ^ P.s⁻¹ := by
      unfold OmA_56f; rw [max_eq_left (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    rw [hΩe, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg ω) hω 2
    calc ‖ω‖ ^ 2 * (2 * A ^ 2) ≤ (B * (n : ℝ) ^ P.s⁻¹) ^ 2 * (2 * A ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : (1 - 2 * δ) * τ ≤ (1 - δ) * τ * Real.exp (-(‖ω‖ ^ 2 / (2 * P.OmA_56f A n ^ 2))) := by
    have h3 := Real.exp_le_exp.2 (neg_le_neg h1)
    calc (1 - 2 * δ) * τ ≤ (1 - δ) * Real.exp (-(B ^ 2 / (2 * A ^ 2))) * τ := mul_le_mul_of_nonneg_right hAe hτ0.le
      _ ≤ (1 - δ) * Real.exp (-(‖ω‖ ^ 2 / (2 * P.OmA_56f A n ^ 2))) * τ := by
          have : 0 ≤ 1 - δ := by linarith
          gcongr
      _ = _ := by ring
  have hf := P.f0_pos_56f ω
  have e1 : P.locFrac_56f σ0sq n ϱ ω = P.f0_56f ω / (P.f0_56f ω + τ) := rfl
  have e2 : P.Fe_56f σ0sq δ ϱ A n ω = P.f0_56f ω + (1 - δ) * τ * Real.exp (-(‖ω‖ ^ 2 / (2 * P.OmA_56f A n ^ 2))) := rfl
  rw [e1, e2, div_mul_div_comm, one_mul]
  refine div_le_div_of_nonneg_left hf.le (by positivity) ?_
  nlinarith

/-- The integral step of the low frequencies. -/
lemma lo_integral_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ϱ : ℝ} (hϱ : 0 < ϱ) (v : Fin q → ℝ)
    {g k : E → ℝ} {C₀ cD cδ ρ₁ : ℝ} (hC₀ : 0 ≤ C₀) (hcD : 0 ≤ cD) (hcδ : 0 ≤ cδ) (hk0 : ∀ ω, 0 ≤ k ω)
    (hk1 : ∀ ω, k ω ≤ C₀) (hk2 : ∀ ω, ρ₁ ≤ ‖ω‖ → k ω ≤ cD) (hgsv : ∀ ω, g ω ^ 2 ≤ P.sv_56f v ω ^ 2)
    (hgφ : ∀ ω, g ω ^ 2 ≤ cδ * (P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2)) :
    ∫ ω, g ω ^ 2 * k ω ≤ C₀ * (q * P.Cℓ ^ 2) * volume.real (closedBall (0 : E) ρ₁) * ∑ a, v a ^ 2 +
      cD * cδ * ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2 := by
  have hΦi := P.integrable_sv_frac_56f σ0sq hσ hd hn hϱ v
  have hS0 : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpt : ∀ ω, g ω ^ 2 * k ω ≤
      (closedBall (0 : E) ρ₁).indicator (fun _ => q * P.Cℓ ^ 2 * (∑ a, v a ^ 2) * C₀) ω +
      cD * cδ * (P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2) := by
    intro ω
    have hr2 : 0 ≤ cD * cδ * (P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2) := by positivity
    by_cases h : ‖ω‖ ≤ ρ₁
    · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 h)]
      have := mul_le_mul ((hgsv ω).trans (P.sv_sq_le_const_56f v ω)) (hk1 ω) (hk0 ω) (by positivity)
      linarith
    · rw [Set.indicator_of_notMem (fun h' => h (mem_closedBall_zero_iff.1 h')), zero_add]
      calc g ω ^ 2 * k ω ≤ (cδ * (P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2)) * cD :=
            mul_le_mul (hgφ ω) (hk2 ω (not_le.1 h).le) (hk0 ω) (by positivity)
        _ = _ := by ring
  have hi1 : Integrable ((closedBall (0 : E) ρ₁).indicator fun _ : E => q * P.Cℓ ^ 2 * (∑ a, v a ^ 2) * C₀) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
    (hi1.add (hΦi.const_mul _)) (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  have e := integral_add hi1 (hΦi.const_mul (cD * cδ))
  refine e.trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, integral_const_mul]
  ring

/-- **Low frequencies**: `tr(Σ'⁻¹M_loΣ'⁻¹M_lo) ≤ C|v|² + 2(1+ε)(1-2δ)⁻²vᵀĨ^{(ϱ)}_nv`, `Σ' = M[F]+(δ/2)σ²I`. -/
theorem hlo_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hnd : P.NlNondegAt_53x) {D : Set E} (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0) {Kn : ℕ → ℕ} (hKn : Tendsto Kn atTop atTop) (x : ∀ n : ℕ, Fin (Kn n) → E) (hxD : ∀ n j, x n j ∈ D)
    {ϱ : ℝ} (hϱ : 0 < ϱ) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    ∃ A₀ ≥ (1 : ℝ), ∀ A ≥ A₀, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      ((specCov volume (x n) (P.Fe_56f σ0sq δ ϱ A (Kn n)) + ((δ / 2) * σ0sq) • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.slo_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω) *
        (specCov volume (x n) (P.Fe_56f σ0sq δ ϱ A (Kn n)) + ((δ / 2) * σ0sq) • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.slo_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω)).trace ≤
      C * ∑ a, v a ^ 2 + 2 * (1 + ε) / (1 - 2 * δ) ^ 2 * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ (Kn n) *ᵥ v)) := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  refine ⟨max 1 (B ^ 2 / δ), le_max_left _ _, fun A hA => ?_⟩
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA2 : B ^ 2 / δ ≤ A := (le_max_right _ _).trans hA
  obtain ⟨C₀, ρ₁, hC₀, hk⟩ := P.christ_family_56f hσ hd hnd hD hvol hfr x hxD hϱ hδ hδ4 hε hA1
  refine ⟨C₀ * (q * P.Cℓ ^ 2) * volume.real (closedBall (0 : E) ρ₁), ?_⟩
  filter_upwards [hKn.eventually_ge_atTop 1] with n hn v
  have hσ' : 0 < δ / 2 * σ0sq := by positivity
  have hFpos := P.Fe_pos_56f hσ hδ4 hϱ A (Kn n)
  have hfF : ∀ ω, P.f0_56f ω / P.Fe_56f σ0sq δ ϱ A (Kn n) ω ≤ 1 := fun ω => by
    rw [div_le_one (hFpos ω)]
    exact le_add_of_nonneg_right (mul_nonneg (lam_nonneg_56f hσ hδ4 hϱ (Kn n)) (Real.exp_pos _).le)
  have hfF0 : ∀ ω, 0 ≤ P.f0_56f ω / P.Fe_56f σ0sq δ ϱ A (Kn n) ω := fun ω => div_nonneg (P.f0_pos_56f ω).le (hFpos ω).le
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, ∀ ω, g ω = P.slo_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω *
      (P.f0_56f ω / P.Fe_56f σ0sq δ ϱ A (Kn n) ω) := ⟨_, fun _ => rfl⟩
  have hgm : Measurable g := by
    rw [show g = _ from funext hg]
    exact (P.slo_meas_56f v _).mul (P.f0_meas_56f.div (P.Fe_meas_56f σ0sq δ ϱ A (Kn n)))
  have hgb : ∀ ω, |g ω| ≤ Real.sqrt (q * P.Cℓ ^ 2 * ∑ a, v a ^ 2) := fun ω => by
    rw [hg, abs_mul, abs_of_nonneg (hfF0 ω)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hfF ω)).trans (P.slo_abs_le_56f v _ ω)
  have hgf : (fun ω => P.slo_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω) =
      fun ω => g ω * P.Fe_56f σ0sq δ ϱ A (Kn n) ω := by
    funext ω
    rw [hg, mul_assoc, div_mul_cancel₀ _ (hFpos ω).ne']
  rw [hgf]
  refine (trace_bessel_noise_56f (x n) hFpos (P.Fe_int_56f hd σ0sq δ ϱ hA1 (Kn n)) hgm hgb hσ').trans ?_
  have hgsv : ∀ ω, g ω ^ 2 ≤ P.sv_56f v ω ^ 2 := fun ω => by
    rw [hg]; unfold slo_56f
    by_cases h : ω ∈ closedBall (0 : E) (B * (Kn n : ℝ) ^ P.s⁻¹)
    · rw [Set.indicator_of_mem h, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hfF0 ω) (hfF ω))
    · rw [Set.indicator_of_notMem h, zero_mul, zero_pow two_ne_zero]; exact sq_nonneg _
  have hgφ : ∀ ω, g ω ^ 2 ≤ (1 / (1 - 2 * δ)) ^ 2 * (P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq (Kn n) ϱ ω ^ 2) := fun ω => by
    rw [hg]; unfold slo_56f
    by_cases h : ω ∈ closedBall (0 : E) (B * (Kn n : ℝ) ^ P.s⁻¹)
    · rw [Set.indicator_of_mem h, mul_pow]
      have h4 := P.frac_le_56f hσ hϱ hδ hδ4 hA1 hA2 hn (mem_closedBall_zero_iff.1 h)
      calc _ ≤ P.sv_56f v ω ^ 2 * (1 / (1 - 2 * δ) * P.locFrac_56f σ0sq (Kn n) ϱ ω) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hfF0 ω) h4 2) (sq_nonneg _)
        _ = _ := by rw [mul_pow]; ring
    · rw [Set.indicator_of_notMem h, zero_mul, zero_pow two_ne_zero]; positivity
  refine (P.lo_integral_56f hσ hd hn hϱ v hC₀ (by positivity) (by positivity)
    (gramDensEps_nonneg (μ := volume) (x n) (fun ω => (hFpos ω).le) (P.Fe_int_56f hd σ0sq δ ϱ hA1 (Kn n)) hσ')
    (fun ω => (hk n ω).1) (fun ω => (hk n ω).2) hgsv hgφ).trans (le_of_eq ?_)
  rw [P.quad_level_56f σ0sq hσ hd D hn hϱ]
  have := h12.ne'
  have hp : (2 * Real.pi) ^ d ≠ 0 := by positivity
  field_simp

/-- **`prop:density`(a)** (`supp/part2.tex`): under `ass:nlnondeg` at the truth (orders `γ_a ≤ d/2`), for `D` bounded with `|D| > 0`
and `|∂D| = 0`, designs of `K_n → ∞` locations in `D` (repeats allowed; the paper's `n` is `K_n`) and radii `r_n > 0` with `N_nr_n → 0` (`N_n = n^{1/(2β)}`, `s = 2β`) and
`limsup_n sup_y ν_n(B(y,r_n))/(n|B_{r_n}|) ≤ ϱ₊`: for every `θ > 0`, `vᵀI_nv ≤ (1+θ)vᵀĨ^{(ϱ₊)}_nv` for all large `n`, for all `v`
in the span of the jet coordinates. -/
theorem density_upper_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hnd : P.NlNondegAt_53x) {D : Set E}
    (hD : Bornology.IsBounded D) (hvol : 0 < (volume D).toReal) (hfr : volume (frontier D) = 0)
    {Kn : ℕ → ℕ} (hKn : Tendsto Kn atTop atTop) (x : ∀ n : ℕ, Fin (Kn n) → E) (hxD : ∀ n j, x n j ∈ D) {rr : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < rr n)
    (hNr : Tendsto (fun n : ℕ => (Kn n : ℝ) ^ P.s⁻¹ * rr n) atTop (𝓝 0)) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hcount : BallCount_56f x rr ϱ) :
    ∀ θ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : Fin q → ℝ,
      v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v) ≤ (1 + θ) * (v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ (Kn n) *ᵥ v)) := by
  classical
  have hs := P.s_pos_56f hd
  -- the quadratic form, set to `0` at `n = 0`
  set J : ℕ → (Fin q → ℝ) → ℝ := fun n v => if 1 ≤ Kn n then v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ (Kn n) *ᵥ v) else 0 with hJ
  have hJe : ∀ n : ℕ, 1 ≤ Kn n → ∀ v, J n v = v ⬝ᵥ (P.whittleLevel_56f σ0sq D ϱ (Kn n) *ᵥ v) := fun n hn v => ite_eq_left hn
  have hJ0 : ∀ n v, 0 ≤ J n v := fun n v => by
    simp only [hJ]; split_ifs with h
    · exact P.quad_level_nonneg_56f σ0sq D ϱ hσ hd h hϱ v
    · exact le_rfl
  set cV := (volume D).toReal / (2 * (2 * Real.pi) ^ d) with hcV
  have hcV0 : 0 < cV := by positivity
  have hJi : ∀ n : ℕ, 1 ≤ Kn n → ∀ v, ∫ ω : E, P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq (Kn n) ϱ ω ^ 2 = cV⁻¹ * J n v :=
    fun n hn v => by rw [hJe n hn, P.quad_level_56f σ0sq hσ hd D hn hϱ, ← mul_assoc, inv_mul_cancel₀ hcV0.ne', one_mul]
  obtain ⟨Ch, hCh, hhi⟩ := P.hhi_56f hσ hd x
  obtain ⟨CN, hCN, hsN⟩ := P.sumN_le_56f σ0sq hσ hd hnd hϱ
  have key := GaussianLean.Skeleton.P2_density_upper (q := q) (nobs := Kn)
    (Sig := fun n => specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))
    (Mlo := fun B n v => specCov volume (x n) (fun ω => P.slo_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω))
    (Mhi := fun B n v => specCov volume (x n) (fun ω => P.shi_56f v (B * (Kn n : ℝ) ^ P.s⁻¹) ω * P.f0_56f ω))
    (Sig' := fun δ A n => specCov volume (x n) (P.Fe_56f σ0sq δ ϱ A (Kn n)) +
      ((δ / 2) * σ0sq) • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))
    (Iq := fun n v => v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v)) (J := J)
    (fun n => posDef_add_noise (specCov_posSemidef (μ := volume) (x n) (fun ω => (P.f0_pos_56f ω).le) (P.f0_int_56f hd)) hσ)
    (fun B n v => specCov_symm _ _) (fun B n v => specCov_symm _ _) hJ0
    (fun B hB n v => P.hrep_56f hσ hd x n v _) ?_ ?_ (κ := P.s - d) (Ch := Ch * (CN * cV⁻¹)) (by linarith [P.s_gt]) ?_ ?_
  · intro θ hθ
    filter_upwards [key θ hθ, hKn.eventually_ge_atTop 1] with n hn hn1 v
    rw [← hJe n hn1]; exact hn v
  · -- `hSchur`
    intro δ hδ hδ4 A hA
    have hΩ1 := P.one_le_OmA_56f hd hA
    refine hSchur_gauss_56f hσ hδ hδ4 hϱ hKn x rr (fun n => P.OmA_56f A (Kn n)) (fun n => lt_of_lt_of_le one_pos (hΩ1 _)) hr ?_ ?_
      (fun ω => (P.f0_pos_56f ω).le) (P.f0_int_56f hd)
    · have h := hNr.const_mul A
      rw [mul_zero] at h
      refine h.congr' ((hKn.eventually_ge_atTop 1).mono fun n hn => ?_)
      show _ = P.OmA_56f A (Kn n) * rr n
      unfold OmA_56f
      rw [max_eq_left (by exact_mod_cast hn : (1 : ℝ) ≤ Kn n)]; ring
    · filter_upwards [hcount (ϱ * (δ / 4)) (by positivity)] with n hn y
      refine (hn y).trans (le_of_eq ?_); ring
  · -- `hlo`
    intro δ hδ hδ4 ε hε B hB
    obtain ⟨A₀, hA₀, h⟩ := P.hlo_56f hσ hd hnd hD hvol hfr hKn x hxD hϱ hδ hδ4 hε hB
    refine ⟨A₀, hA₀, fun A hA => ?_⟩
    obtain ⟨C, hC⟩ := h A hA
    refine ⟨C, ?_⟩
    filter_upwards [hC, hKn.eventually_ge_atTop 1] with n hn hn1 v
    rw [hJe n hn1]; exact hn v
  · -- `hhi`
    intro B hB η hη
    filter_upwards [hKn.eventually hsN, hKn.eventually_ge_atTop 1] with n hn hn1 v
    refine (hhi B hB n hn1 v).trans ?_
    have h1 := hn v
    rw [hJi n hn1] at h1
    have hB0 : 0 ≤ B ^ (-(P.s - d)) := Real.rpow_nonneg (by linarith) _
    calc _ ≤ Ch * B ^ (-(P.s - d)) * (CN * (cV⁻¹ * J n v)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCh hB0)
      _ = Ch * (CN * cV⁻¹) * B ^ (-(P.s - d)) * J n v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hJ0 n v)
  · -- `hv`
    intro η hη
    filter_upwards [hKn.eventually (P.sumsq_small_56f σ0sq hσ hd hγd hnd hϱ (η * cV) (by positivity)), hKn.eventually_ge_atTop 1]
      with n hn hn1 v
    have h1 := hn v
    rw [hJi n hn1] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp

end MLEJets.Bridge.P1ScoreLocal'
