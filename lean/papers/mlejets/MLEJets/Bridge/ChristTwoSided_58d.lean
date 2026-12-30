import MLEJets.Bridge.TaperLow_58d

/-!
# The diagonal of `Π_h` with a rate, both sides

Paper: `supp/part2.tex`, Step 2 of the proof of `prop:secondlimit`: on the full grid `G_h = D ∩ hℤ^d`, for `ω ∈ C_h`,
`|ω| ≥ ρ₀`, uniformly in `h ≤ h₀`, `|Π_h(ω,ω) - |D|(2π)^{-d}| ≤ C|ω|^{-1/4}`.

* `diagG_ge_58d`: `|u(ω)|² ≤ Π(ω,ω)‖u‖²` for `u` in the span;
* `diagG_upper_58d`: the upper half, constants independent of the design;
* **`twosided_58d`**: the two-sided bound, with the tapered vector `u`, `|u(ω)|²/‖u‖² ≥ c_D - C|ω|^{-1/4}`, and its mass at
  distance more than `|ω|^{1/2}` from `ω`;
* **`score_diag_58d`**: `|s_J²(Π_h - c_D)| ≤ C(1+|ω|)^{-d-1/4}` on `C_h`, `θ_J` of order `d/2`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.SecondR58d

open MeasureTheory Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel MLEJets.TraceR56g
open GaussianLean.FoldRatioBound MLEJets.TrR57g MLEJets.Bridge GaussianLean.Skeleton MLEJets.Partials19b
open scoped InnerProductSpace ComplexConjugate ENNReal Real

variable {d q n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_vsum_58d {h : ℝ} {m : Fin n → Fin d → ℤ} {F : E → ℝ} (hpos : ∀ ω, 0 < F ω) (c : Fin n → ℂ) (η : E) :
    ‖∑ j, c j * vGf_57g h m F j η‖ ^ 2 = F η * ‖∑ j, c j * gwave h (m j) η‖ ^ 2 := by
  have : ∑ j, c j * vGf_57g h m F j η = ((√(F η) : ℝ) : ℂ) * ∑ j, c j * gwave h (m j) η := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [vGf_57g]; ring
  rw [this, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hpos η).le]

section One

variable {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFm : Measurable F)
  (hFi : IntegrableOn F (Ch h)) (hFe : ∀ ω, F (-ω) = F ω) (hpos : ∀ ω, 0 < F ω) (hm : Function.Injective m)
include hh hFm hFi hFe hpos hm

/-- `|u(ω)|² ≤ Π(ω,ω)‖u‖²`, `u = ∑c_jv_j`. -/
theorem diagG_ge_58d (c : Fin n → ℂ) (ω : E) :
    ‖∑ j, c j * vGf_57g h m F j ω‖ ^ 2 ≤ diagG_57g h m F ω * ∫ η in Ch h, ‖∑ j, c j * vGf_57g h m F j η‖ ^ 2 := by
  have hG := SigF_unit_57g hh hFm hFi hFe hpos hm
  set K : Fin n → ℂ := fun l => ∑ k, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * conj (vGf_57g h m F k ω)
  set w : L2Ch_56g d h := ∑ l, K l • vG_57g h m F l with hwdef
  have h0 : ∀ p, ⟪w, vG_57g h m F p⟫_ℂ = vGf_57g h m F p ω := by
    intro p
    simp only [w, K, sum_inner, inner_smul_left, gramG_57g hh hFm hFi hFe hpos, map_sum, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l, (((SigF_57g h m F)⁻¹ k l : ℝ) : ℂ) * vGf_57g h m F k ω * (SigF_57g h m F l p : ℂ) =
        (if k = p then 1 else 0) * vGf_57g h m F k ω := by
      intro k
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (SigF_57g h m F) hG) k) p
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
      push_cast at h2
      have h3 : ((if k = p then (1 : ℝ) else 0 : ℝ) : ℂ) = if k = p then (1 : ℂ) else 0 := by split_ifs <;> simp
      rw [← h3, ← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [this]; simp
  have hKd : ∑ l, K l * vGf_57g h m F l ω = (diagG_57g h m F ω : ℂ) := by
    rw [← diagG_eq_57g, kerG_57g]
    simp only [K, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [SigF_inv_symm_57g l k]; ring
  have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = (diagG_57g h m F ω : ℂ) := by
    have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, ← hKd]
    conv_lhs => rw [show w = ∑ l, K l • vG_57g h m F l from rfl, inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right]; exact congrArg _ (h0 l)
  have hw' : ‖w‖ ^ 2 = diagG_57g h m F ω := Complex.ofReal_injective hw
  set U : L2Ch_56g d h := ∑ l, c l • vG_57g h m F l with hUdef
  have hU : ⟪w, U⟫_ℂ = ∑ j, c j * vGf_57g h m F j ω := by
    rw [hUdef, inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right, h0 l]
  have hUc : U =ᵐ[volume.restrict (Ch h)] fun η => ∑ l, c l * vGf_57g h m F l η := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ η ∂(volume.restrict (Ch h)), ∀ k : Fin n,
        (c k • vG_57g h m F k : L2Ch_56g d h) η = c k * vGf_57g h m F k η := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (c k) (vG_57g h m F k), vG_coe_57g hh hFm hFi hFe hpos (m := m) k] with η h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1] with η h1
    exact Finset.sum_congr rfl fun k _ => h1 k
  have hUn : ‖U‖ ^ 2 = ∫ η in Ch h, ‖∑ j, c j * vGf_57g h m F j η‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h1 : ((‖U‖ ^ 2 : ℝ) : ℂ) = ⟪U, U⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hUc] with η hη
    rw [hη, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hU, ← hw', ← hUn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm w U) 2

end One

/-- The upper half, with constants independent of the design. -/
theorem diagG_upper_58d {D : Set E} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) (hV : 0 < (volume (closure D)).toReal)
    {F : ℝ → E → ℝ} {CF M Cg : ℝ} (hM : 0 ≤ M) (hPF : P3PcFactsHyp F CF M Cg)
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω) (hFi : ∀ h, 0 < h → IntegrableOn (F h) (Ch h))
    (hFe : ∀ h, 0 < h → ∀ ω, F h (-ω) = F h ω) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      (∀ h, 0 < h → h ≤ 1 → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m → (∀ k, h • (zE (m k) : E) ∈ D) →
        ∀ ω, 0 ≤ diagG_57g h m (F h) ω ∧ diagG_57g h m (F h) ω ≤ C) ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m → (∀ k, h • (zE (m k) : E) ∈ D) →
        ∀ ω ∈ Ch h, 8 ≤ ‖ω‖ →
          diagG_57g h m (F h) ω ≤ (volume (closure D)).toReal / (2 * π) ^ d + C * (1 + ‖ω‖) ^ (-(1 / 4 : ℝ)) := by
  classical
  have hr : (d : ℝ) < (d : ℝ) + 1 := by linarith
  obtain ⟨CD, Cdec, hCD, hker⟩ := scaledKernels_56e hD hL (M + ((d : ℝ) + 1) + (d : ℝ) + 5 / 2)
  obtain ⟨C₀, hC₀, hb⟩ := (christoffel_grid_periodic hD hV F hPF.CF_nonneg hPF.pos hPF.meas hper hPF.ratio hPF.grad).1
  obtain ⟨C, h₀, hC, hh₀, hh₀1, hrate⟩ := christoffel_grid_rate (Cd := GaussianLean.foldOneConst 1 ((d : ℝ) + 1) d)
    (r := (d : ℝ) + 1) F hPF.CF_nonneg (GaussianLean.foldOneConst_nonneg zero_le_one) hCD (by positivity) (by linarith) hker
    hPF.pos hPF.meas hPF.ratio hPF.grad
  have hTT : ∀ (h : ℝ) (n : ℕ) (m : Fin n → Fin d → ℤ), (∀ k, h • (zE (m k) : E) ∈ D) →
      ∀ t ∈ Finset.univ.image (fun k => h • (zE (m k) : E)), t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k := by
    intro h n m hmD t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hmD k, m k, (latticePt_eq_smul_zE h (m k)).symm⟩
  refine ⟨max C₀ C, h₀, hC₀.trans (le_max_left _ _), hh₀, hh₀1, fun h hh hh1 n m hm hmD ω => ?_,
    fun h hh hhh₀ n m hm hmD ω hω hω8 => ?_⟩
  · have hle := diagG_le_57g hh (hPF.meas h) (hFi h hh) (hFe h hh) (hPF.pos h hh) hm ω
    refine ⟨hle.1, (hle.2 C₀ hC₀ fun a N₀ hN hNle => ?_).trans (le_max_left _ _)⟩
    simp only [sum_wave_57g (smul_zE_inj_58d hh hm)] at hNle ⊢
    exact hb h hh hh1 _ (hTT h n m hmD) _ N₀ hN hNle ω
  · have hle := diagG_le_57g hh (hPF.meas h) (hFi h hh) (hFe h hh) (hPF.pos h hh) hm ω
    have h1 : diagG_57g h m (F h) ω ≤ (volume (closure D)).toReal / (2 * π) ^ d + C * (1 + ‖ω‖) ^ (-(1 / 4 : ℝ)) := by
      refine hle.2 _ (by positivity) fun a N₀ hN hNle => ?_
      simp only [sum_wave_57g (smul_zE_inj_58d hh hm)] at hNle ⊢
      have := hrate h hh hhh₀ _ (fun t ht => (hTT h n m hmD t ht).1)
        (fun R hR0 hR => localMass_gridNorm hh (hhh₀.trans hh₀1) (hPF.meas h) (hper h hh)
          (fun t ht => (hTT h n m hmD t ht).2) hR hr) ω hω hω8 _ N₀ hN hNle
      rwa [finrank_euclideanSpace_fin] at this
    refine h1.trans ?_
    gcongr; exact le_max_right _ _

section AB

variable {Θ' : Set (P3Vec q)} {f : P3Vec q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {c C β : ℝ}
  (H : AssAB_56a Θ' f γ c C β)
include H

/-- `f_{θ,h}` satisfies the hypotheses of `lem:christoffel`. -/
lemma pcFacts_58d {θ : P3Vec q} (hθ : θ ∈ Θ') :
    0 ≤ 2 * β ∧ ∃ CF Cg : ℝ, P3PcFactsHyp (fun h => foldE (d := d) h (f θ)) CF (2 * β) Cg := by
  have hC := (H.C_pos hθ).le
  have hc' : 0 < c * (√(d : ℝ) + 1) ^ (-(2 * β)) := mul_pos H.c_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hgrad : ∀ η, ‖fderiv ℝ (f θ) η‖ ≤ √d * C * GaussianLean.wEnv 1 η * f θ η := fun η => by
    refine (norm_fderiv_le_sqrt_mul_gradNorm (((H.c1 θ hθ).1.differentiable one_ne_zero) η)).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((H.b2 θ hθ η).trans ?_) (Real.sqrt_nonneg _)
    rw [← mul_assoc]
    have := (pos_58d H hθ η).le
    have := wEnvE_le_wEnv (d := d) zero_le_one η
    gcongr
  exact ⟨(Nat.cast_nonneg d).trans H.decay.le, _, _, p3PcFactsHyp_foldE hc' (fun η => (sup_58d H hθ η).1)
    (fun η => (sup_58d H hθ η).2) H.decay (by positivity : 0 ≤ √(d : ℝ) * C) (H.c1 θ hθ).1.continuous.measurable
    (fun η => (((H.c1 θ hθ).1.differentiable one_ne_zero) η).hasFDerivAt) hgrad⟩

/-- **Step 2 of `prop:secondlimit`**, on the full grid of step `h` in `D`. -/
theorem twosided_58d {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D) (hL : LipBoundary_56e D)
    {θ : P3Vec q} (hθ : θ ∈ Θ') :
    ∃ C' ρ₀ h₀ : ℝ, 0 < C' ∧ 8 ≤ ρ₀ ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
      (∀ h, 0 < h → h ≤ 1 → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m → (∀ k, h • (zE (m k) : E) ∈ D) →
        ∀ ω, 0 ≤ diagPi_56g h m (f θ) ω ∧ diagPi_56g h m (f θ) ω ≤ C') ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
        (∀ z, (∃ k, m k = z) ↔ h • (zE z : E) ∈ D) → ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ →
        |diagPi_56g h m (f θ) ω - volume.real D / (2 * π) ^ d| ≤ C' * ‖ω‖ ^ (-(1 / 4) : ℝ) ∧
        ∃ a : Fin n → ℂ, ∃ N : ℝ, 0 < N ∧ N = ∫ η in Ch h, ‖∑ j, a j * vFun_56g h m (f θ) j η‖ ^ 2 ∧
          volume.real D / (2 * π) ^ d - C' * ‖ω‖ ^ (-(1 / 4) : ℝ) ≤ ‖∑ j, a j * vFun_56g h m (f θ) j ω‖ ^ 2 / N ∧
          ∫ η in Ch h ∩ {η | ‖ω‖ ^ (1 / 2 : ℝ) < GaussianLean.distH h (η - ω)}, ‖∑ j, a j * vFun_56g h m (f θ) j η‖ ^ 2 ≤
            C' * ‖ω‖ ^ (-(1 / 4) : ℝ) * N := by
  have hcl : (volume (closure D)).toReal = volume.real D := by
    rw [Measure.real]; congr 1
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc volume (closure D) ≤ volume (D ∪ frontier D) := measure_mono (by rw [closure_eq_self_union_frontier])
      _ ≤ volume D + volume (frontier D) := measure_union_le _ _
      _ = volume D := by rw [volume_frontier_56e hD hL, add_zero]
  have hV : 0 < (volume (closure D)).toReal := hcl ▸ hD0
  obtain ⟨hM, CF, Cg, hPF⟩ := pcFacts_58d H hθ
  have hper : ∀ h, 0 < h → ∀ q (ω : E), foldE h (f θ) (ω + dualPt h q) = foldE h (f θ) ω := fun h _ q ω => foldE_add_dual h _ q ω
  have hFi : ∀ h, 0 < h → IntegrableOn (foldE (d := d) h (f θ)) (Ch h) := fun h hh =>
    (foldDens_of_56g hh (gridSymb_58d H hθ hh) fun ω => (pos_58d H hθ ω).le).integrableOn_foldE
  have hFe : ∀ h, 0 < h → ∀ ω : E, foldE h (f θ) (-ω) = foldE h (f θ) ω := fun h _ ω => foldE_neg_of_even (H.even θ hθ) ω
  obtain ⟨C₁, h₀, hC₁, hh₀, hh₀1, hb, hup⟩ := diagG_upper_58d hD hL hV hM hPF hper hFi hFe
  obtain ⟨C₂, ρ, hC₂, hρ, hlow⟩ := taper_vec_58d hD hL hV hPF.CF_nonneg hM hPF.pos hper hPF.ratio hPF.grad
  have hdg : ∀ h, 0 < h → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), diagPi_56g h m (f θ) = diagG_57g h m (foldE h (f θ)) :=
    fun h hh n m => diag_eq_58d hh (gridSymb_58d H hθ hh) fun ω => pos_58d H hθ ω
  refine ⟨C₁ + C₂, max 8 ρ, h₀, by positivity, le_max_left _ _, hh₀, hh₀1, fun h hh hh1 n m hm hmD ω => ?_,
    fun h hh hhh₀ n m hm hmD ω hω hρω => ?_⟩
  · rw [hdg h hh]
    have := hb h hh hh1 n m hm hmD ω
    exact ⟨this.1, this.2.trans (by linarith)⟩
  · have hω8 : 8 ≤ ‖ω‖ := (le_max_left _ _).trans hρω
    have hω0 : 0 < ‖ω‖ := by linarith
    set x := ‖ω‖ ^ (-(1 / 4) : ℝ)
    have hx : 0 < x := by positivity
    obtain ⟨a, N, hN, hNe, h1, h2⟩ := hlow h hh (hhh₀.trans hh₀1) n m hm hmD ω hω ((le_max_right _ _).trans hρω)
    rw [hcl] at h1
    have hnv : ∀ η, ‖∑ j, a j * vFun_56g h m (f θ) j η‖ ^ 2 = foldE h (f θ) η * ‖∑ j, a j * gwave h (m j) η‖ ^ 2 :=
      fun η => norm_vsum_58d (hPF.pos h hh) a η
    have hge := diagG_ge_58d hh (hPF.meas h) (hFi h hh) (hFe h hh) (hPF.pos h hh) hm a ω
    simp only [norm_vsum_58d (hPF.pos h hh)] at hge
    rw [← hNe] at hge
    have h3 : volume.real D / (2 * π) ^ d - C₂ * x ≤ diagG_57g h m (foldE h (f θ)) ω :=
      le_of_mul_le_mul_right (h1.trans hge) hN
    have h4 := hup h hh hhh₀ n m hm (fun k => (hmD _).1 ⟨k, rfl⟩) ω hω hω8
    rw [hcl] at h4
    have h5 : (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) ≤ x := Real.rpow_le_rpow_of_nonpos hω0 (by linarith) (by norm_num)
    have h6 : C₁ * (1 + ‖ω‖) ^ (-(1 / 4) : ℝ) ≤ C₁ * x := by gcongr
    have h7 : 0 ≤ C₁ * x := by positivity
    have h8 : 0 ≤ C₂ * x := by positivity
    refine ⟨?_, a, N, hN, ?_, ?_, ?_⟩
    · rw [hdg h hh, abs_le]; constructor <;> linarith
    · simp only [hnv]; exact hNe
    · rw [hnv, le_div_iff₀ hN]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hN.le) h1
      linarith
    · simp only [hnv]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hN.le)
      linarith

/-- **The integrand of `B_h`**: `|s_J²(Π_h(ω,ω) - c_D)| ≤ C(1+|ω|)^{-d-1/4}` on `C_h`, uniformly in `h ≤ h₀`. -/
theorem score_diag_58d {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < volume.real D) (hL : LipBoundary_56e D)
    {θ : P3Vec q} (hθ : θ ∈ Θ') (J : Fin q) (hJ : γ J = d / 2) :
    ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
      (∀ z, (∃ k, m k = z) ↔ h • (zE z : E) ∈ D) → ∀ ω ∈ Ch h,
      |scoreS_58d h f θ J ω ^ 2 * (diagPi_56g h m (f θ) ω - volume.real D / (2 * π) ^ d)| ≤
        C' * (1 + ‖ω‖) ^ (-(d : ℝ) - 1 / 4) := by
  obtain ⟨C₁, ρ₀, h₀, hC₁, hρ₀, hh₀, hh₀1, hb, hts⟩ := twosided_58d H hD hD0 hL hθ
  obtain ⟨K, hK0, hK⟩ := score_le_58d H hθ J
  set cD := volume.real D / (2 * π) ^ d
  have hcD : 0 ≤ cD := by positivity
  set Q := 2 * C₁ + (C₁ + cD) * (1 + ρ₀) ^ (1 / 4 : ℝ)
  have hρ : 0 < 1 + ρ₀ := by linarith
  have hQ : 0 < Q := by positivity
  refine ⟨(K ^ 2 + 1) * Q, h₀, by positivity, hh₀, hh₀1, fun h hh hhh₀ n m hm hmD ω hω => ?_⟩
  set y := 1 + ‖ω‖
  have hy : 0 < y := by positivity
  have h1 : |diagPi_56g h m (f θ) ω - cD| ≤ Q * y ^ (-(1 / 4) : ℝ) := by
    have hyp : 0 < y ^ (-(1 / 4) : ℝ) := by positivity
    rcases le_total ρ₀ ‖ω‖ with hω' | hω'
    · refine (hts h hh hhh₀ n m hm hmD ω hω hω').1.trans ?_
      have hω0 : 0 < ‖ω‖ := by linarith
      have h2 : ‖ω‖ ^ (-(1 / 4) : ℝ) ≤ 2 * y ^ (-(1 / 4) : ℝ) := by
        have h3 : (2 * ‖ω‖) ^ (-(1 / 4) : ℝ) ≤ y ^ (-(1 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hy (by simp only [y]; linarith) (by norm_num)
        rw [Real.mul_rpow (by norm_num) hω0.le] at h3
        have h4 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 4) : ℝ) := by
          rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h5 : 0 < ‖ω‖ ^ (-(1 / 4) : ℝ) := by positivity
        nlinarith
      have h6 : 0 ≤ (C₁ + cD) * (1 + ρ₀) ^ (1 / 4 : ℝ) := by positivity
      calc C₁ * ‖ω‖ ^ (-(1 / 4) : ℝ) ≤ C₁ * (2 * y ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = 2 * C₁ * y ^ (-(1 / 4) : ℝ) := by ring
        _ ≤ _ := by gcongr; simp only [Q]; linarith
    · have h2 := hb h hh (hhh₀.trans hh₀1) n m hm (fun k => (hmD _).1 ⟨k, rfl⟩) ω
      have h3 : |diagPi_56g h m (f θ) ω - cD| ≤ C₁ + cD := by rw [abs_le]; constructor <;> linarith
      have h4 : 1 ≤ (1 + ρ₀) ^ (1 / 4 : ℝ) * y ^ (-(1 / 4) : ℝ) := by
        rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hy.le (by simp only [y]; linarith) (by norm_num)
      calc |diagPi_56g h m (f θ) ω - cD| ≤ (C₁ + cD) * 1 := by linarith
        _ ≤ (C₁ + cD) * ((1 + ρ₀) ^ (1 / 4 : ℝ) * y ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = (C₁ + cD) * (1 + ρ₀) ^ (1 / 4 : ℝ) * y ^ (-(1 / 4) : ℝ) := by ring
        _ ≤ _ := by gcongr; simp only [Q]; linarith
  have h2 : scoreS_58d h f θ J ω ^ 2 ≤ K ^ 2 * y ^ (-(d : ℝ)) := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) ((hK h hh (hhh₀.trans hh₀1)).2 ω hω) 2
    rw [sq_abs, mul_pow, hJ, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hy.le] at h3
    refine h3.trans (le_of_eq ?_); congr 2; push_cast; ring
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), show -(d : ℝ) - 1 / 4 = -(d : ℝ) + -(1 / 4) by ring, Real.rpow_add hy]
  calc scoreS_58d h f θ J ω ^ 2 * |diagPi_56g h m (f θ) ω - cD| ≤ (K ^ 2 * y ^ (-(d : ℝ))) * (Q * y ^ (-(1 / 4) : ℝ)) := by
        gcongr
    _ = K ^ 2 * Q * (y ^ (-(d : ℝ)) * y ^ (-(1 / 4) : ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith

end AB

end MLEJets.SecondR58d

