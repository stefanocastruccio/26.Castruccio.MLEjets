import MLEJets.Bridge.TaperTools_58d

/-!
# The tapered test vector: lower bound of `Π_h(ω,ω)` with a rate and its localisation

Paper: `supp/part2.tex`, Step 2 of the proof of `prop:secondlimit`: `ω ∈ C_h`, `w = |ω|^{-1/4}`, `R = |ω|^{1/2}`; the test
polynomial `p(η) = h^d∑_tψ_w(t)e^{i⟨t,ω-η⟩}`, `N = ∫_{C_h}F_h|p|²`.

* `taper_vec_58d`: for `|ω| ≥ ρ₀`, uniformly in `0 < h ≤ 1`: `N > 0`, `F_h(ω)|p(ω)|² ≥ (|D̄|(2π)^{-d} - C|ω|^{-1/4})N`, and
  `∫_{C_h, δ_h(η-ω) > R}F_h|p|² ≤ C|ω|^{-1/4}N`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.SecondR58d

open MeasureTheory GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel GaussianLean.Taper
open MLEJets.Bridge Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal Real

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Slow variation, upper direction: `F_h(ω+x) ≤ exp(2C_gR/|ω|)F_h(ω)` for `|x| ≤ R ≤ |ω|/2`. -/
lemma kappa_rev_58d {F : ℝ → E → ℝ} {Cg : ℝ} (hg : GridGrad F Cg) (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω)
    {h : ℝ} (hh : 0 < h) {ω : E} (hω : ω ∈ Ch h) {R : ℝ} (h2R : 2 * R ≤ ‖ω‖) (hω0 : 0 < ‖ω‖)
    (x : E) (hx : ‖x‖ ≤ R) : F h (ω + x) ≤ Real.exp (2 * Cg * R / ‖ω‖) * F h ω := by
  have hCg := hg.Cg_nonneg
  set s := segment ℝ ω (ω + x)
  have hseg : ∀ y ∈ s, ‖ω‖ / 2 ≤ GaussianLean.distH h y := by
    intro y hy
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    have hy' : ω - (a • ω + b • (ω + x)) = -(b • x) := by
      have : a • ω + b • (ω + x) = (a + b) • ω + b • x := by rw [smul_add, add_smul]; abel
      rw [this, hab, one_smul]; abel
    have hd := distH_le_add h ω (a • ω + b • (ω + x))
    rw [hy', norm_neg, norm_smul, Real.norm_of_nonneg hb] at hd
    have hbz : b * ‖x‖ ≤ R := by
      have : b ≤ 1 := by linarith
      calc b * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
        _ ≤ R := by linarith
    have := norm_le_distH_of_mem_Ch hh hω
    linarith
  have hdiff : ∀ y ∈ s, DifferentiableAt ℝ (fun y => Real.log (F h y)) y :=
    fun y _ => ((hg.diff h hh) y).log (hpos h hh y).ne'
  have hbound : ∀ y ∈ s, ‖fderiv ℝ (fun y => Real.log (F h y)) y‖ ≤ 2 * Cg / ‖ω‖ := by
    intro y hy
    have hd := hseg y hy
    refine (hg.grad h hh y).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith [GaussianLean.distH_nonneg h y]) hω0]
    nlinarith
  have hmv := (convex_segment ω (ω + x)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ ω (ω + x)) (right_mem_segment ℝ ω (ω + x))
  simp only [add_sub_cancel_left, Real.norm_eq_abs] at hmv
  have hΔ : Real.log (F h (ω + x)) - Real.log (F h ω) ≤ 2 * Cg * R / ‖ω‖ := by
    refine (le_abs_self _).trans (hmv.trans ?_)
    rw [div_mul_eq_mul_div]
    gcongr
  have hF1 := hpos h hh ω
  have hF2 := hpos h hh (ω + x)
  refine (Real.log_le_log_iff hF2 (by positivity)).1 ?_
  rw [Real.log_mul (Real.exp_pos _).ne' hF1.ne', Real.log_exp]; linarith

lemma far_real_58d {t x M r : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (ht : (x ^ 2)⁻¹ ≤ t) (hs : 0 ≤ M + r) :
    (1 + t) ^ M * (1 + x * t) ^ (-(2 * (M + r) + 1)) ≤ x * (1 + t) ^ (-r) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set s := M + r
  set U := 1 + x * t with hU
  have hU0 : 0 < U := by positivity
  have h1 : 1 + t ≤ x⁻¹ * U := by
    rw [hU, mul_add, ← mul_assoc, inv_mul_cancel₀ hx0.ne', one_mul, mul_one]
    linarith [(one_le_inv₀ hx0).2 hx1]
  have h2 : x⁻¹ ≤ U := by
    have : x * (x ^ 2)⁻¹ ≤ x * t := by gcongr
    have e : x * (x ^ 2)⁻¹ = x⁻¹ := by field_simp
    rw [e] at this; linarith
  have h3 : (1 + t) ^ s ≤ x⁻¹ ^ s * U ^ s := by
    rw [← Real.mul_rpow (by positivity) hU0.le]; exact Real.rpow_le_rpow (by positivity) h1 hs
  have h4 : x⁻¹ ^ (s + 1) ≤ U ^ (s + 1) := Real.rpow_le_rpow (by positivity) h2 (by linarith)
  have h5 : (1 + t) ^ s ≤ x * U ^ (2 * s + 1) := by
    have e : x * U ^ (2 * s + 1) = x * U ^ (s + 1) * U ^ s := by
      rw [mul_assoc, ← Real.rpow_add hU0]; congr 2; ring
    have e2 : x⁻¹ ^ s = x * x⁻¹ ^ (s + 1) := by
      rw [Real.rpow_add (by positivity) s 1, Real.rpow_one]; field_simp
    rw [e]
    refine h3.trans ?_
    rw [e2]; gcongr
  have h6 : (1 + t) ^ M = (1 + t) ^ s * (1 + t) ^ (-r) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; simp only [s]; ring
  rw [h6, Real.rpow_neg hU0.le, mul_right_comm]
  gcongr
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h5

lemma exp_small_58d {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : Real.exp y ≤ 1 + 2 * y := by
  have h := Real.add_one_le_exp (-y)
  have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos y
  nlinarith

/-- The algebra of the lower bound. -/
lemma low_algebra_58d {V a A B x N F0 C1 C3 K : ℝ} (hV : 0 < V) (ha : 0 < a) (hx : 0 ≤ x)
    (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3) (hK : 0 ≤ K) (hF : 0 < F0) (hBA : B ≤ A) (hB : V - C3 * x ≤ B) (hx3 : C3 * x ≤ V / 2)
    (hN0 : 0 ≤ N) (hN : N ≤ F0 * ((1 + C1 * x) * (a * B) + K * x)) :
    (V / a - (C3 + V * C1 + 2 * K / a) / a * x) * N ≤ F0 * A ^ 2 := by
  set C := (C3 + V * C1 + 2 * K / a) / a
  have hC : 0 ≤ C := by positivity
  have hBV : V / 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  rcases le_or_gt (V / a - C * x) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hN0).trans (by positivity)
  · refine (mul_le_mul_of_nonneg_left hN h.le).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hF.le
    have hA2 : (V - C3 * x) * B ≤ A ^ 2 := by nlinarith
    refine le_trans ?_ hA2
    have e : a * C = C3 + V * C1 + 2 * K / a := by simp only [C]; field_simp
    have e1 : (V / a - C * x) * ((1 + C1 * x) * (a * B) + K * x) =
        (V - a * C * x) * (1 + C1 * x) * B + (V / a - C * x) * (K * x) := by field_simp
    rw [e1, e]
    have h1 : (V / a - C * x) * (K * x) ≤ 2 * K / a * x * B := by
      calc (V / a - C * x) * (K * x) ≤ V / a * (K * x) := by gcongr; linarith [mul_nonneg hC hx]
        _ = 2 * K / a * x * (V / 2) := by field_simp
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ (C3 + V * C1 + 2 * K / a) * x * (C1 * x) * B := by positivity
    nlinarith

set_option maxHeartbeats 1600000 in
theorem taper_vec_58d {D : Set E} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) (hV : 0 < (volume (closure D)).toReal)
    {F : ℝ → E → ℝ} {CF M Cg : ℝ} (hCF : 0 ≤ CF) (hM : 0 ≤ M) (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω)
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω)
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ)) (hg : GridGrad F Cg) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 1 ≤ ρ₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
      (∀ z, (∃ k, m k = z) ↔ h • (zE z : E) ∈ D) → ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → ∃ c : Fin n → ℂ, ∃ N : ℝ, 0 < N ∧
        N = ∫ η in Ch h, F h η * ‖∑ j, c j * gwave h (m j) η‖ ^ 2 ∧
        ((volume (closure D)).toReal / (2 * π) ^ d - C * ‖ω‖ ^ (-(1 / 4) : ℝ)) * N ≤
          F h ω * ‖∑ j, c j * gwave h (m j) ω‖ ^ 2 ∧
        ∫ η in Ch h ∩ {η | ‖ω‖ ^ (1 / 2 : ℝ) < GaussianLean.distH h (η - ω)}, F h η * ‖∑ j, c j * gwave h (m j) η‖ ^ 2 ≤
          C * ‖ω‖ ^ (-(1 / 4) : ℝ) * N := by
  obtain ⟨φ, hφ⟩ := exists_moll_56e (V := E)
  have hCg := hg.Cg_nonneg
  set V := (volume (closure D)).toReal
  set a : ℝ := (2 * π) ^ d
  have ha : 0 < a := by positivity
  set r : ℝ := (d : ℝ) + 1
  have hr : 0 ≤ r := by positivity
  obtain ⟨Cp, hCp, hdec⟩ := gridFT_le_58d hφ (K := (2 * (M + r) + 1) / 2) (by positivity)
  obtain ⟨C₃, hC₃, hcount⟩ := taper_count_58d hD hL
  obtain ⟨G, hG, hgT⟩ := gT_int_58d (d := d)
  set P := volume.real D * Cp
  have hP : 0 ≤ P := by positivity
  set K₁ := (CF + 1) * P ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  set C₃' := C₃ * (3 + √d)
  have hC₃' : 0 ≤ C₃' := by positivity
  set K := K₁ * G
  have hK : 0 ≤ K := by positivity
  set C₁ := 4 * Cg
  set Cf := (C₃' + V * C₁ + 2 * K / a) / a + 8 * K / (a * V) + 1
  -- smallness of `x`
  set δ : ℝ := 1 / (4 + 4 * Cg + √d * π + √d + 2 * C₃' / V + 4 * K / (a * V)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hden : 0 < 4 + 4 * Cg + √d * π + √d + 2 * C₃' / V + 4 * K / (a * V) := by positivity
  refine ⟨Cf, max 1 (δ ^ (-4 : ℝ)), by positivity, le_max_left _ _, fun h hh hh1 n m hmi hm ω hω hρ => ?_⟩
  have hω1 : 1 ≤ ‖ω‖ := (le_max_left _ _).trans hρ
  have hω0 : 0 < ‖ω‖ := by linarith
  set x := ‖ω‖ ^ (-(1 / 4) : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hxδ : x ≤ δ := by
    have h1 : δ ^ (-4 : ℝ) ≤ ‖ω‖ := (le_max_right _ _).trans hρ
    have h2 := Real.rpow_le_rpow_of_nonpos (z := (-(1 / 4) : ℝ)) (by positivity) h1 (by norm_num)
    rwa [← Real.rpow_mul hδ0.le, show (-4 : ℝ) * -(1 / 4) = 1 by norm_num, Real.rpow_one] at h2
  have hxs : x * (4 + 4 * Cg + √d * π + √d + 2 * C₃' / V + 4 * K / (a * V)) ≤ 1 := by
    rw [hδ, le_div_iff₀ hden] at hxδ; exact hxδ
  have n1 : 0 ≤ x * Cg := by positivity
  have n2 : 0 ≤ x * (√d * π) := by positivity
  have n3 : 0 ≤ x * √d := by positivity
  have n4 : 0 ≤ x * (2 * C₃' / V) := by positivity
  have n5 : 0 ≤ x * (4 * K / (a * V)) := by positivity
  have s1 : x ≤ 1 / 4 := by linarith
  have s2 : x * Cg ≤ 1 / 4 := by linarith
  have s3 : x * (√d * π) ≤ 1 := by linarith
  have s4 : C₃' * x ≤ V / 2 := by
    have : x * (2 * C₃' / V) ≤ 1 := by linarith
    rw [mul_div_assoc', div_le_one hV] at this; linarith
  have s5 : K * x ≤ a * V / 4 := by
    have : x * (4 * K / (a * V)) ≤ 1 := by linarith
    rw [mul_div_assoc', div_le_one (by positivity)] at this; linarith
  have hx4 : x ^ 4 = ‖ω‖⁻¹ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hω0.le, ← Real.rpow_neg_one]; norm_num
  have hR : ‖ω‖ ^ (1 / 2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hω0.le, ← Real.rpow_neg hω0.le]; norm_num
  have hωx : ‖ω‖ = (x ^ 4)⁻¹ := by rw [hx4, inv_inv]
  -- `h ≤ x`
  have hhx : h ≤ x := by
    have hsd : 0 < √(d : ℝ) * π := by
      by_contra hneg
      have h0 : √(d : ℝ) * π = 0 := le_antisymm (not_lt.1 hneg) (by positivity)
      have := norm_le_of_mem_Ch hh hω
      rw [mul_div_assoc', h0, zero_div] at this; linarith
    have h1 := norm_le_of_mem_Ch hh hω
    rw [hωx, mul_div_assoc', le_div_iff₀ hh, inv_mul_le_iff₀ (by positivity)] at h1
    calc h ≤ x ^ 4 * (√d * π) := h1
      _ = x ^ 3 * (x * (√d * π)) := by ring
      _ ≤ x ^ 3 * 1 := by gcongr
      _ = x * x ^ 2 := by ring
      _ ≤ x * 1 := by gcongr; nlinarith
      _ = x := mul_one _
  -- the taper
  set S := inS_58d D x
  have hSm : MeasurableSet S := isOpen_interior.measurableSet
  have hSD : S ⊆ D := inS_sub_58d hx0
  have hSb : Bornology.IsBounded S := hD.subset hSD
  set ψ := smInd_56e φ S x
  have hψ := fun y => smInd_mem_56e (w := x) hφ hSm y
  have hψ0 : ∀ z, z ∉ Set.range m → ψ (h • zE z) = 0 := fun z hz =>
    taper_zero_58d hφ hx0 fun h' => hz ((hm z).2 h')
  set c : Fin n → ℂ := fun j => gridVec h ψ ω (m j)
  have hp : ∀ η, ∑ j, c j * gwave h (m j) η = gridFT h ψ ω η := fun η => sum_gridVec_gwave hmi hψ0 ω η
  have hcn : ∀ j, ‖c j‖ = h ^ d * ψ (h • zE (m j)) := fun j => by
    simp only [c, gridVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (hψ _).1, abs_of_pos (by positivity)]
  set B := h ^ d * ∑ j, ψ (h • zE (m j)) ^ 2 with hBdef
  set A := h ^ d * ∑ j, ψ (h • zE (m j)) with hAdef
  have hBA : B ≤ A := by
    simp only [hBdef, hAdef]; gcongr with j _
    have := hψ (h • zE (m j)); nlinarith
  have hpω : ‖∑ j, c j * gwave h (m j) ω‖ ^ 2 = A ^ 2 := by
    have : ∑ j, c j * gwave h (m j) ω = ((A : ℝ) : ℂ) := by
      simp only [hAdef, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, gridVec, gwave]
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsx : √(d : ℝ) * h ≤ √d * x := by gcongr
  have hB : V - C₃' * x ≤ B := by
    refine le_trans ?_ (hcount φ hφ x h hx0 hh (by linarith) n m hm)
    have : C₃ * (3 * x + √d * h) ≤ C₃ * (3 * x + √d * x) := by gcongr
    simp only [C₃']; nlinarith
  have hW : ∫ η in Ch h, ‖∑ j, c j * gwave h (m j) η‖ ^ 2 = a * B := by
    rw [parseval_58d hh hmi]
    simp only [hcn, mul_pow, ← Finset.mul_sum, hBdef, a, div_pow]
    field_simp
  set p : E → ℂ := fun η => ∑ j, c j * gwave h (m j) η with hpdef
  have hpc : Continuous p := continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_gwave h _)
  have hFc : Continuous (F h) := (hg.diff h hh).continuous
  set F0 := F h ω
  have hF0 : 0 < F0 := hpos h hh ω
  -- pointwise bounds
  have hrep : ∀ η ∈ Ch h, ∃ ζ : E, ∃ q, q ∈ box_58d d ∧ ζ = η - ω + dualPt h q ∧ ‖ζ‖ ≤ GaussianLean.distH h (η - ω) ∧
      F h η = F h (ω + ζ) := fun η hη => by
    obtain ⟨q, hq, hle⟩ := exists_rep_58d hh hω hη
    refine ⟨_, q, hq, rfl, hle, ?_⟩
    rw [← hper h hh q η]; congr 1; abel
  have hfar : ∀ η ∈ Ch h, (x ^ 2)⁻¹ ≤ GaussianLean.distH h (η - ω) →
      ‖p η‖ ^ 2 ≤ K₁ * x * gT_58d h ω η ∧ F h η * ‖p η‖ ^ 2 ≤ F0 * (K₁ * x * gT_58d h ω η) := fun η hη ht => by
    obtain ⟨ζ, q, hq, hζ, hle, hFη⟩ := hrep η hη
    set t := GaussianLean.distH h (η - ω)
    have ht0 : 0 ≤ t := GaussianLean.distH_nonneg _ _
    have hU : 0 < 1 + x * t := by positivity
    have h1 : ‖p η‖ ^ 2 ≤ P ^ 2 * (1 + x * t) ^ (-(2 * (M + r) + 1)) := by
      have h0 := hdec S x h hSm hSb hh hhx ω η
      have h0' : ‖p η‖ ≤ P * (1 + x * t) ^ (-((2 * (M + r) + 1) / 2)) := by
        simp only [hpdef]; rw [hp η]; refine h0.trans ?_
        simp only [P]; gcongr
        exact hD.measure_lt_top.ne
      refine (pow_le_pow_left₀ (norm_nonneg _) h0' 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hU.le]; congr 2; push_cast; ring
    have h2 := far_real_58d (M := M) (r := r) hx0 (by linarith) ht (by positivity)
    have h3 : (1 + t) ^ (-r) ≤ gT_58d h ω η := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun p => (1 + ‖η - ω + dualPt h p‖) ^ (-((d : ℝ) + 1)))
        (fun p _ => by positivity) hq)
      rw [← hζ]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp only [r]; linarith)
    have h4 : (1 : ℝ) ≤ (1 + t) ^ M := Real.one_le_rpow (by linarith) hM
    have h5 : (1 + t) ^ M * ‖p η‖ ^ 2 ≤ P ^ 2 * (x * gT_58d h ω η) := by
      calc (1 + t) ^ M * ‖p η‖ ^ 2 ≤ (1 + t) ^ M * (P ^ 2 * (1 + x * t) ^ (-(2 * (M + r) + 1))) := by gcongr
        _ = P ^ 2 * ((1 + t) ^ M * (1 + x * t) ^ (-(2 * (M + r) + 1))) := by ring
        _ ≤ P ^ 2 * (x * (1 + t) ^ (-r)) := by gcongr
        _ ≤ _ := by gcongr
    have hgn := (hgT h ω).2.1 η
    have h6 : 0 ≤ P ^ 2 * (x * gT_58d h ω η) := by positivity
    have h7 : K₁ * x * gT_58d h ω η = (CF + 1) * (P ^ 2 * (x * gT_58d h ω η)) := by simp only [K₁]; ring
    refine ⟨?_, ?_⟩
    · rw [h7]
      have : ‖p η‖ ^ 2 ≤ (1 + t) ^ M * ‖p η‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h4
      nlinarith
    · have h8 := hratio h hh hh1 (ω + ζ) ζ
      rw [add_sub_cancel_right, ← hFη] at h8
      have h9 : CF * (1 + ‖ζ‖) ^ M * F0 ≤ CF * (1 + t) ^ M * F0 := by gcongr
      calc F h η * ‖p η‖ ^ 2 ≤ CF * (1 + t) ^ M * F0 * ‖p η‖ ^ 2 := by gcongr; exact h8.trans h9
        _ = F0 * (CF * ((1 + t) ^ M * ‖p η‖ ^ 2)) := by ring
        _ ≤ F0 * (CF * (P ^ 2 * (x * gT_58d h ω η))) := by gcongr
        _ ≤ _ := by rw [h7]; gcongr; linarith
  have hnear : ∀ η ∈ Ch h, GaussianLean.distH h (η - ω) ≤ (x ^ 2)⁻¹ → F h η ≤ (1 + C₁ * x) * F0 ∧ F0 ≤ 2 * F h η := fun η hη ht => by
    obtain ⟨ζ, q, hq, hζ, hle, hFη⟩ := hrep η hη
    have h2R : 2 * (x ^ 2)⁻¹ ≤ ‖ω‖ := by
      rw [hωx, show (x ^ 4)⁻¹ = (x ^ 2)⁻¹ * (x ^ 2)⁻¹ by rw [← mul_inv]; ring_nf]
      gcongr
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; nlinarith
    have hy : 2 * Cg * (x ^ 2)⁻¹ / ‖ω‖ = 2 * Cg * x ^ 2 := by rw [hωx]; field_simp
    have hyx : 2 * Cg * x ^ 2 ≤ 2 * (x * Cg) := by nlinarith
    have hy0 : 0 ≤ 2 * Cg * x ^ 2 := by positivity
    have he := exp_small_58d hy0 (by linarith)
    have h1 := kappa_rev_58d hg hpos hh hω h2R hω0 ζ (hle.trans ht)
    have h2 := kappa_rate_of_gridGrad hg hpos hh hω h2R hω0 (-ζ) (by rw [norm_neg]; exact hle.trans ht)
    rw [hy, ← hFη] at h1
    rw [hy, sub_neg_eq_add, ← hFη] at h2
    have hFp := hpos h hh η
    constructor
    · refine h1.trans ?_
      gcongr
      simp only [C₁]; nlinarith
    · refine h2.trans ?_
      gcongr
      nlinarith
  have hgn := (hgT h ω).2.1
  have hup : ∀ η ∈ Ch h, F h η * ‖p η‖ ^ 2 ≤ (1 + C₁ * x) * F0 * ‖p η‖ ^ 2 + F0 * (K₁ * x) * gT_58d h ω η := fun η hη => by
    have := hgn η
    rcases le_total (GaussianLean.distH h (η - ω)) ((x ^ 2)⁻¹) with ht | ht
    · have h1 := mul_le_mul_of_nonneg_right (hnear η hη ht).1 (sq_nonneg ‖p η‖)
      have : 0 ≤ F0 * (K₁ * x) * gT_58d h ω η := by positivity
      linarith
    · have h1 := (hfar η hη ht).2
      have : 0 ≤ (1 + C₁ * x) * F0 * ‖p η‖ ^ 2 := by positivity
      linarith
  have hlo : ∀ η ∈ Ch h, F0 / 2 * ‖p η‖ ^ 2 - F0 / 2 * (K₁ * x) * gT_58d h ω η ≤ F h η * ‖p η‖ ^ 2 := fun η hη => by
    have := hgn η
    have hFp := hpos h hh η
    rcases le_total (GaussianLean.distH h (η - ω)) ((x ^ 2)⁻¹) with ht | ht
    · have h1 := mul_le_mul_of_nonneg_right (hnear η hη ht).2 (sq_nonneg ‖p η‖)
      have : 0 ≤ F0 / 2 * (K₁ * x) * gT_58d h ω η := by positivity
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (hfar η hη ht).1 (by positivity : 0 ≤ F0 / 2)
      have : 0 ≤ F h η * ‖p η‖ ^ 2 := by positivity
      linarith
  -- integrals
  have hCm := measurableSet_Ch (d := d) h
  have i1 : IntegrableOn (fun η => ‖p η‖ ^ 2) (Ch h) := (hpc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Ch h)
  have i2 : IntegrableOn (fun η => F h η * ‖p η‖ ^ 2) (Ch h) :=
    (hFc.mul (hpc.norm.pow 2)).continuousOn.integrableOn_compact (isCompact_Ch h)
  have i3 : IntegrableOn (gT_58d h ω) (Ch h) := (hgT h ω).1.integrableOn
  have i4 : ∫ η in Ch h, gT_58d h ω η ≤ G :=
    (setIntegral_le_integral (hgT h ω).1 (ae_of_all _ hgn)).trans (hgT h ω).2.2
  set N := ∫ η in Ch h, F h η * ‖p η‖ ^ 2 with hN
  have hNup : N ≤ F0 * ((1 + C₁ * x) * (a * B) + K * x) := by
    have h1 := setIntegral_mono_on i2 ((i1.const_mul ((1 + C₁ * x) * F0)).add (i3.const_mul (F0 * (K₁ * x)))) hCm hup
    have h2 : ∫ η in Ch h, ((1 + C₁ * x) * F0 * ‖p η‖ ^ 2 + F0 * (K₁ * x) * gT_58d h ω η) =
        (1 + C₁ * x) * F0 * (a * B) + F0 * (K₁ * x) * ∫ η in Ch h, gT_58d h ω η := by
      rw [integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, hW]
    have h3 : F0 * (K₁ * x) * ∫ η in Ch h, gT_58d h ω η ≤ F0 * (K₁ * x) * G := by gcongr
    refine h1.trans (h2.le.trans ?_)
    simp only [K]; linarith
  have hNlo : F0 * (a * V / 8) ≤ N := by
    have h1 := setIntegral_mono_on ((i1.const_mul (F0 / 2)).sub (i3.const_mul (F0 / 2 * (K₁ * x)))) i2 hCm hlo
    have h2 : ∫ η in Ch h, (F0 / 2 * ‖p η‖ ^ 2 - F0 / 2 * (K₁ * x) * gT_58d h ω η) =
        F0 / 2 * (a * B) - F0 / 2 * (K₁ * x) * ∫ η in Ch h, gT_58d h ω η := by
      rw [integral_sub (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, hW]
    have h3 : F0 / 2 * (K₁ * x) * ∫ η in Ch h, gT_58d h ω η ≤ F0 / 2 * (K₁ * x) * G := by gcongr
    have h4 : a * (V / 2) ≤ a * B := by gcongr; linarith
    have h5 : F0 * (a * V / 8) ≤ F0 / 2 * (a * B) - F0 / 2 * (K₁ * x) * G := by
      have e : F0 / 2 * (a * B) - F0 / 2 * (K₁ * x) * G = F0 * ((a * B - K * x) / 2) := by simp only [K]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hF0.le
    exact h5.trans ((by linarith : _ ≤ _).trans (h2.symm.le.trans h1))
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNlo
  refine ⟨c, N, hNpos, rfl, ?_, ?_⟩
  · rw [hpω]
    have h1 := low_algebra_58d (N := N) hV ha hx0.le (by positivity : 0 ≤ C₁) hC₃' hK hF0 hBA hB s4 hNpos.le hNup
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hNpos.le) h1
    have : (C₃' + V * C₁ + 2 * K / a) / a * x ≤ Cf * x := by
      gcongr; simp only [Cf]; have : 0 ≤ 8 * K / (a * V) := by positivity
      linarith
    linarith
  · rw [hR]
    set T : Set E := {η | (x ^ 2)⁻¹ < GaussianLean.distH h (η - ω)}
    have hTm : MeasurableSet T := measurableSet_lt measurable_const
      ((continuous_distH_58d h).comp (continuous_id.sub continuous_const)).measurable
    have h1 := setIntegral_mono_on (i2.mono_set (inter_subset_left (t := T)))
      ((i3.mono_set (inter_subset_left (t := T))).const_mul (F0 * (K₁ * x))) (hCm.inter hTm)
      fun η hη => by
        have := (hfar η hη.1 (le_of_lt hη.2)).2
        rwa [← mul_assoc] at this
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ η in Ch h ∩ T, gT_58d h ω η ≤ G :=
      (setIntegral_le_integral (hgT h ω).1 (ae_of_all _ hgn)).trans (hgT h ω).2.2
    calc F0 * (K₁ * x) * ∫ η in Ch h ∩ T, gT_58d h ω η ≤ F0 * (K₁ * x) * G := by gcongr
      _ = 8 * K / (a * V) * x * (F0 * (a * V / 8)) := by simp only [K]; field_simp
      _ ≤ 8 * K / (a * V) * x * N := by gcongr
      _ ≤ Cf * x * N := by
        gcongr; simp only [Cf]
        have : 0 ≤ (C₃' + V * C₁ + 2 * K / a) / a := by positivity
        linarith

end MLEJets.SecondR58d
