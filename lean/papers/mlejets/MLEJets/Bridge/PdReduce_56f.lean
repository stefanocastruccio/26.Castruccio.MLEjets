import MLEJets.Bridge.PdSums_56f
import MLEJets.Bridge.PdCubes_56f

/-!
# `eq:pd-red`, the local-density Whittle information and the cubes

* `quad_rho_56f`: `vᵀĨ^ρ_nv = (2(2π)^d)⁻¹∫_D∫s_v²φ_{ρ(x)}²dωdx`.
* **`rho_reduce_56f`**: `∫_D∫s_v²φ_{ρ(x)}² ≤ (1+η)²L^d∑_i∫s_v²φ_{ρ_{i-}}² + δ∫s_v²φ_{ρ₊}²`, and `≥ |D|(c_ρ/ρ₊)²∫s_v²φ_{ρ₊}²`.
* `hrep_sv_56f`: `2vᵀI_nv = tr(Σ⁻¹M[s_vf]Σ⁻¹M[s_vf])`; `sv_even_56f`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.DensCounterR56f MLEJets.DensityR56f

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma Jl_mono_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ϱ' ϱ : ℝ} (h0 : 0 < ϱ') (h : ϱ' ≤ ϱ) (v : Fin q → ℝ) :
    P.Jl_56f σ0sq ϱ' n v ≤ P.Jl_56f σ0sq ϱ n v := by
  refine integral_mono (P.integrable_sv_frac_56f σ0sq hσ hd hn h0 v) (P.integrable_sv_frac_56f σ0sq hσ hd hn (h0.trans_le h) v) fun ω => ?_
  have h1 := P.locFrac_mono_56f σ0sq hσ hn h0 h ω
  have h2 := P.locFrac_nonneg_56f σ0sq hσ n h0.le ω
  show P.sv_56f v ω ^ 2 * _ ≤ P.sv_56f v ω ^ 2 * _
  gcongr

lemma Jl_scale_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ϱ' ϱ : ℝ} (h0 : 0 < ϱ') (h : ϱ' ≤ ϱ) (v : Fin q → ℝ) :
    (ϱ' / ϱ) ^ 2 * P.Jl_56f σ0sq ϱ n v ≤ P.Jl_56f σ0sq ϱ' n v := by
  unfold Jl_56f
  rw [← integral_const_mul]
  have hϱ := h0.trans_le h
  refine integral_mono ((P.integrable_sv_frac_56f σ0sq hσ hd hn hϱ v).const_mul _) (P.integrable_sv_frac_56f σ0sq hσ hd hn h0 v) fun ω => ?_
  have h1 := P.locFrac_scale_56f σ0sq hσ hn h0 h ω
  have h2 := P.locFrac_nonneg_56f σ0sq hσ n hϱ.le ω
  have h3 : (ϱ' / ϱ * P.locFrac_56f σ0sq n ϱ ω) ^ 2 ≤ P.locFrac_56f σ0sq n ϱ' ω ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc (ϱ' / ϱ) ^ 2 * (P.sv_56f v ω ^ 2 * P.locFrac_56f σ0sq n ϱ ω ^ 2) = P.sv_56f v ω ^ 2 * (ϱ' / ϱ * P.locFrac_56f σ0sq n ϱ ω) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- The entries `x ↦ ∫s_as_bφ_{ρ(x)}²` are continuous on `D̄`. -/
lemma entry_cont_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {D : Set E} {ρ : E → ℝ} (hρc : ContinuousOn ρ D)
    {cρ ϱ : ℝ} (hcρ : 0 < cρ) (hρ : ∀ y ∈ D, cρ ≤ ρ y) (hρp : ∀ y ∈ D, ρ y ≤ ϱ) (hϱ : 0 < ϱ) (a b : Fin q) :
    ContinuousOn (fun x => ∫ ω : E, P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n (ρ x) ω ^ 2) D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine continuousOn_of_dominated (bound := fun ω => ‖P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n ϱ ω ^ 2‖)
    (fun x hx => (P.integrable_whittle_56f σ0sq hσ hd hn (hcρ.trans_le (hρ x hx)) a b).aestronglyMeasurable)
    (fun x hx => Eventually.of_forall fun ω => ?_) (P.integrable_whittle_56f σ0sq hσ hd hn hϱ a b).norm (Eventually.of_forall fun ω => ?_)
  · rw [norm_mul, norm_mul (P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h0 := hcρ.trans_le (hρ x hx)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (P.locFrac_nonneg_56f σ0sq hσ n h0.le ω) (P.locFrac_mono_56f σ0sq hσ hn h0 (hρp x hx) ω) 2
  · have h1 : ContinuousOn (fun x => Real.exp (P.ℓ P.θ0 P.η0 ω) /
        (Real.exp (P.ℓ P.θ0 P.η0 ω) + σ0sq / ((2 * Real.pi) ^ d * n * ρ x))) D := by
      refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul hρc) fun x hx => ?_)) fun x hx => ?_
      · exact (mul_pos (mul_pos (pow_pos (by positivity) d) hn') (hcρ.trans_le (hρ x hx))).ne'
      · exact (add_pos (Real.exp_pos (P.ℓ P.θ0 P.η0 ω)) (div_pos hσ (mul_pos (mul_pos (pow_pos (by positivity) d) hn') (hcρ.trans_le (hρ x hx))))).ne'
    exact continuousOn_const.mul (h1.pow 2)

/-- `vᵀĨ^ρ_nv = (2(2π)^d)⁻¹∫_D∫s_v²φ_{ρ(x)}²`. -/
theorem quad_rho_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {D : Set E} (hD : Bornology.IsBounded D) {ρ : E → ℝ}
    (hρc : ContinuousOn ρ (closure D)) {cρ ϱ : ℝ} (hcρ : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) (hρp : ∀ y ∈ closure D, ρ y ≤ ϱ) (hϱ : 0 < ϱ)
    (v : Fin q → ℝ) :
    IntegrableOn (fun x => P.Jl_56f σ0sq (ρ x) n v) D ∧
    v ⬝ᵥ (P.whittleRho_56f σ0sq D ρ n *ᵥ v) = 1 / (2 * (2 * Real.pi) ^ d) * ∫ x in D, P.Jl_56f σ0sq (ρ x) n v := by
  set G : Fin q → Fin q → E → ℝ := fun a b x =>
    ∫ ω : E, P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) * P.locFrac_56f σ0sq n (ρ x) ω ^ 2 with hG
  have hGi : ∀ a b, IntegrableOn (G a b) (closure D) := fun a b =>
    (P.entry_cont_56f σ0sq hσ hd hn hρc hcρ hρ hρp hϱ a b).integrableOn_compact hD.isCompact_closure
  have hGD : ∀ a b, IntegrableOn (G a b) D := fun a b => (hGi a b).mono_set subset_closure
  have e : ∀ x ∈ closure D, P.Jl_56f σ0sq (ρ x) n v = ∑ a, ∑ b, v a * v b * G a b x := by
    intro x hx
    have h0 := hcρ.trans_le (hρ x hx)
    unfold Jl_56f
    simp_rw [P.sv_sq_frac_eq_56f σ0sq]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (P.integrable_whittle_56f σ0sq hσ hd hn h0 a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (P.integrable_whittle_56f σ0sq hσ hd hn h0 a b).const_mul _]
    exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  have hi : IntegrableOn (fun x => ∑ a, ∑ b, v a * v b * G a b x) (closure D) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hGi a b).const_mul _
  have hJi : IntegrableOn (fun x => P.Jl_56f σ0sq (ρ x) n v) (closure D) :=
    hi.congr_fun (fun x hx => (e x hx).symm) isClosed_closure.measurableSet
  refine ⟨hJi.mono_set subset_closure, ?_⟩
  have e2 : ∫ x in D, P.Jl_56f σ0sq (ρ x) n v = ∫ x in D, ∑ a, ∑ b, v a * v b * G a b x := by
    refine integral_congr_ae ?_
    have : ∀ᵐ x ∂(volume.restrict (closure D)), P.Jl_56f σ0sq (ρ x) n v = ∑ a, ∑ b, v a * v b * G a b x :=
      (ae_restrict_iff' isClosed_closure.measurableSet).2 (Eventually.of_forall e)
    exact ae_restrict_of_ae_restrict_of_subset subset_closure this
  rw [e2, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hGD a b).const_mul _, Finset.mul_sum]
  simp only [dotProduct, mulVec, whittleRho_56f, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hGD a b).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]; simp only [G]; ring

/-- **`eq:pd-red`** (the cubes). -/
theorem rho_reduce_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {D : Set E} (hD : Bornology.IsBounded D) {ρ : E → ℝ}
    (hρc : ContinuousOn ρ (closure D)) {cρ ϱ : ℝ} (hcρ : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) (hρp : ∀ y ∈ closure D, ρ y ≤ ϱ) (hϱ : 0 < ϱ)
    {η δ L : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hL : 0 < L) {I : Finset (Fin d → ℤ)} {ρm : (Fin d → ℤ) → ℝ}
    (hI : ∀ k ∈ I, Taper.cube (fun i => L * k i) L ⊆ interior D) (hv : volume.real (D \ ⋃ k ∈ I, cellK_56f L k) ≤ δ)
    (hm : ∀ k ∈ I, cρ ≤ ρm k ∧ ∀ y ∈ Taper.cube (fun i => L * k i) L, ρm k ≤ ρ y ∧ ρ y ≤ (1 + η) * ρm k) (v : Fin q → ℝ) :
    ∫ x in D, P.Jl_56f σ0sq (ρ x) n v ≤ (1 + η) ^ 2 * (L ^ d * ∑ k ∈ I, P.Jl_56f σ0sq (ρm k) n v) + δ * P.Jl_56f σ0sq ϱ n v ∧
    (volume D).toReal * (cρ / ϱ) ^ 2 * P.Jl_56f σ0sq ϱ n v ≤ ∫ x in D, P.Jl_56f σ0sq (ρ x) n v := by
  classical
  obtain ⟨hGi, -⟩ := P.quad_rho_56f σ0sq hσ hd hn hD hρc hcρ hρ hρp hϱ v
  set G : E → ℝ := fun x => P.Jl_56f σ0sq (ρ x) n v with hG
  have hDfin : volume D < ⊤ := hD.measure_lt_top
  have hG0 : ∀ x, 0 ≤ G x := fun x => P.Jl_nonneg_56f σ0sq _ n v
  have hcl : ∀ᵐ x ∂(volume.restrict D), x ∈ closure D :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  constructor
  · set U : Set E := ⋃ k ∈ I, cellK_56f L k with hU
    have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ => cellK_meas_56f L k
    have hUD : U ⊆ D := iUnion₂_subset fun k hk => (cellK_sub_56f hL k).trans ((hI k hk).trans interior_subset)
    have hsplit := integral_inter_add_sdiff (μ := volume) (f := G) hUm hGi
    rw [inter_eq_right.2 hUD] at hsplit
    rw [← hsplit]
    have h1 : ∫ x in U, G x = ∑ k ∈ I, ∫ x in cellK_56f L k, G x := by
      refine integral_biUnion_finset _ (fun k _ => cellK_meas_56f L k) (fun k _ l _ hkl => ?_) fun k hk =>
        hGi.mono_set ((cellK_sub_56f hL k).trans ((hI k hk).trans interior_subset))
      refine Set.disjoint_left.2 fun y hy hy' => hkl ?_
      exact latPt_injective_56f hL ((show cellPt_56f L y = latPt_56f L k from hy).symm.trans hy')
    have h2 : ∀ k ∈ I, ∫ x in cellK_56f L k, G x ≤ (1 + η) ^ 2 * (L ^ d * P.Jl_56f σ0sq (ρm k) n v) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := hm k hk
      have hfin : volume (cellK_56f (d := d) L k) < ⊤ := by rw [cellK_vol_56f hL]; exact ENNReal.ofReal_lt_top
      have h3 : ∫ x in cellK_56f L k, G x ≤ ∫ x in cellK_56f (d := d) L k, (1 + η) ^ 2 * P.Jl_56f σ0sq (ρm k) n v := by
        refine setIntegral_mono_on (hGi.mono_set ((cellK_sub_56f hL k).trans ((hI k hk).trans interior_subset)))
          (integrableOn_const hfin.ne) (cellK_meas_56f L k) fun x hx => ?_
        obtain ⟨h4, h5⟩ := hk2 x (cellK_sub_56f hL k hx)
        have hm0 := hcρ.trans_le hk1
        have hx0 := hm0.trans_le h4
        have h6 := P.Jl_scale_56f σ0sq hσ hd hn hm0 h4 v
        have hJ0 := hG0 x
        have h7 : 1 / (1 + η) ≤ ρm k / ρ x := by rw [div_le_div_iff₀ (by linarith) hx0]; linarith
        have h8 : (1 / (1 + η)) ^ 2 * G x ≤ P.Jl_56f σ0sq (ρm k) n v :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h7 2) hJ0).trans h6
        calc G x = (1 + η) ^ 2 * ((1 / (1 + η)) ^ 2 * G x) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
      refine h3.trans (le_of_eq ?_)
      rw [setIntegral_const, Measure.real, cellK_vol_56f hL, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
    have h9 : ∫ x in D \ U, G x ≤ δ * P.Jl_56f σ0sq ϱ n v := by
      have hfin : volume (D \ U) < ⊤ := (measure_mono sdiff_subset).trans_lt hDfin
      have h3 : ∫ x in D \ U, G x ≤ ∫ x in D \ U, P.Jl_56f σ0sq ϱ n v := by
        refine integral_mono_ae (hGi.mono_set sdiff_subset) (integrableOn_const hfin.ne) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hcl] with x hx
        exact P.Jl_mono_56f σ0sq hσ hd hn (hcρ.trans_le (hρ x hx)) (hρp x hx) v
      refine h3.trans ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hv (P.Jl_nonneg_56f σ0sq _ n v)
    rw [h1]
    refine add_le_add ((Finset.sum_le_sum h2).trans (le_of_eq ?_)) h9
    rw [Finset.mul_sum, Finset.mul_sum]
  · have h3 : ∫ x in D, (cρ / ϱ) ^ 2 * P.Jl_56f σ0sq ϱ n v ≤ ∫ x in D, G x := by
      refine integral_mono_ae (integrableOn_const hDfin.ne) hGi ?_
      filter_upwards [hcl] with x hx
      have hx0 := hcρ.trans_le (hρ x hx)
      refine le_trans ?_ (P.Jl_scale_56f σ0sq hσ hd hn hx0 (hρp x hx) v)
      have := hρ x hx
      exact mul_le_mul_of_nonneg_right (by gcongr) (P.Jl_nonneg_56f σ0sq _ n v)
    rw [setIntegral_const, smul_eq_mul] at h3
    calc _ = volume.real D * ((cρ / ϱ) ^ 2 * P.Jl_56f σ0sq ϱ n v) := by rw [Measure.real]; ring
      _ ≤ _ := h3

lemma Dl_even_56f (a : Fin q) (ω : E) : P.Dℓ P.θ0 P.η0 (-ω) (Pi.single a 1) = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := by
  have h1 := P.d1 P.θ0 P.θ0_mem P.η0 P.η0_mem (-ω)
  have h2 := P.d1 P.θ0 P.θ0_mem P.η0 P.η0_mem ω
  have h3 : HasFDerivAt (fun t => P.ℓ t P.η0 ω) (P.Dℓ P.θ0 P.η0 (-ω)) P.θ0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [P.U_open.mem_nhds P.θ0_mem] with t ht
    exact (P.even t ht P.η0 P.η0_mem ω).symm
  rw [h3.unique h2]

lemma sv_even_56f (v : Fin q → ℝ) (ω : E) : P.sv_56f v (-ω) = P.sv_56f v ω := by
  unfold sv_56f; exact Finset.sum_congr rfl fun a _ => by rw [P.Dl_even_56f]

/-- `2vᵀI_nv = tr(Σ⁻¹M[s_vf]Σ⁻¹M[s_vf])`. -/
theorem hrep_sv_56f (hσ : 0 < σ0sq) (hd : 1 ≤ d) {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) (n : ℕ) (v : Fin q → ℝ) :
    2 * (v ⬝ᵥ (P.jetInfo_53x Kn x σ0sq n *ᵥ v)) =
      ((specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.sv_56f v ω * P.f0_56f ω) *
        (specCov volume (x n) P.f0_56f + σ0sq • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))⁻¹ *
        specCov volume (x n) (fun ω => P.sv_56f v ω * P.f0_56f ω)).trace := by
  have hcos : ∀ (j k : Fin (Kn n)) {g : E → ℝ}, Integrable g →
      Integrable fun ω : E => Real.cos (inner ℝ ω (x n j - x n k)) * g ω := fun j k g hg =>
    hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h1 : specCov volume (x n) (fun ω => P.slo_56f v 1 ω * P.f0_56f ω) +
      specCov volume (x n) (fun ω => P.shi_56f v 1 ω * P.f0_56f ω) = specCov volume (x n) (fun ω => P.sv_56f v ω * P.f0_56f ω) := by
    ext j k
    simp only [Matrix.add_apply, specCov, Matrix.of_apply]
    rw [← integral_add (hcos j k (P.mul_f0_int_56f hd (P.slo_meas_56f v 1) (P.slo_abs_le_56f v 1)))
      (hcos j k (P.mul_f0_int_56f hd (P.shi_meas_56f v 1) (P.shi_abs_le_56f v 1)))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_add, ← add_mul, P.slo_add_shi_56f]
  rw [P.hrep_56f hσ hd x n v 1, h1]

end MLEJets.Bridge.P1ScoreLocal'
