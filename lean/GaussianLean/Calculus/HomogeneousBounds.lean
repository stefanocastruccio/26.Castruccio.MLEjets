import Mathlib
/-!
# Derivative bounds for homogeneous functions, and Taylor bounds for functions `C²` on an open set

* `norm_iteratedFDeriv_homog_le`: if `F` is `Cⁿ` on `{x ≠ 0}` and homogeneous of degree `-s`
  (`F(t x) = t^{-s} F(x)`, `t > 0`), then `‖D^i F(x)‖ ≤ C‖x‖^{-s-i}` for `x ≠ 0`, `i ≤ n` (`C` = the maximum of
  `‖D^i F‖` on the unit sphere).
* `abs_sub_le_of_contDiffOn_segment`: first-order mean value bound for `F` `C¹` on an open set containing a segment.
* `taylor2_bound_on`: `|g(k+η) - g(k) - Dg(k)η| ≤ B‖η‖²` for `g` `C²` on an open set containing `[k, k+η]`, with
  `‖D²g‖ ≤ B` on the segment (the local version of `GaussianLean.taylor2_bound`).

No `sorry`, no `axiom`.
-/

open Set Metric

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Derivative bounds for a function homogeneous of degree `-s` off the origin.** -/
theorem norm_iteratedFDeriv_homog_le {F : V → ℝ} {s : ℝ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F {x | x ≠ 0}) (hhom : ∀ t : ℝ, 0 < t → ∀ x : V, x ≠ 0 → F (t • x) = t ^ (-s) * F x)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ x : V, x ≠ 0 → ‖iteratedFDeriv ℝ i F x‖ ≤ C * ‖x‖ ^ (-s - i) := by
  set U : Set V := {x | x ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hUd : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  -- continuity of `D^i F` on `U`, hence a bound on the unit sphere
  have hcont : ContinuousOn (iteratedFDeriv ℝ i F) U := by
    have := hF.continuousOn_iteratedFDerivWithin hi hUd
    exact this.congr fun x hx => (iteratedFDerivWithin_of_isOpen i hU hx).symm
  have hsph : sphere (0 : V) 1 ⊆ U := fun x hx => by
    simp only [U, mem_ofPred_eq]; intro h; simp [h] at hx
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn (hcont.mono hsph)
  refine ⟨max K 0, le_max_right _ _, fun x hx => ?_⟩
  have ht : 0 < ‖x‖ := norm_pos_iff.2 hx
  set t := ‖x‖
  set L : V →L[ℝ] V := t⁻¹ • ContinuousLinearMap.id ℝ V
  have hLx : ∀ z, L z = t⁻¹ • z := fun z => rfl
  have hLpre : L ⁻¹' U = U := by
    ext z; simp only [mem_preimage, U, mem_ofPred_eq, hLx, ne_eq, smul_eq_zero, inv_eq_zero,
      ht.ne', false_or]
  -- `F = t^{-s} (F ∘ L)` on `U`
  have heq : ∀ z ∈ U, F z = t ^ (-s) * (F ∘ L) z := by
    intro z hz
    have := hhom t⁻¹ (inv_pos.2 ht) z hz
    simp only [Function.comp_apply, hLx, this]
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    field_simp
  have hFL : ContDiffOn ℝ n (F ∘ L) U := by
    have := hF.comp L.contDiff.contDiffOn (s := U) (fun z hz => by
      have : z ∈ L ⁻¹' U := by rw [hLpre]; exact hz
      exact this)
    exact this
  have hev : F =ᶠ[nhds x] (t ^ (-s) • (F ∘ L)) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => by
      rw [Pi.smul_apply, smul_eq_mul]; exact heq z hz
  have hLxU : L x ∈ U := by
    show L x ∈ U
    have : x ∈ L ⁻¹' U := by rw [hLpre]; exact hx
    exact this
  have hcomp : iteratedFDeriv ℝ i (F ∘ L) x =
      (iteratedFDeriv ℝ i F (L x)).compContinuousLinearMap fun _ => L := by
    have h1 := L.iteratedFDerivWithin_comp_right hF hUd (by rw [hLpre]; exact hUd) hLxU hi
    rw [hLpre] at h1
    rw [← iteratedFDerivWithin_of_isOpen i hU hx, h1, iteratedFDerivWithin_of_isOpen i hU hLxU]
  have hconst : iteratedFDeriv ℝ i (t ^ (-s) • (F ∘ L)) x =
      t ^ (-s) • iteratedFDeriv ℝ i (F ∘ L) x := by
    have hca : ContDiffAt ℝ i (F ∘ L) x := ((hFL.of_le hi).contDiffAt (hU.mem_nhds hx))
    exact iteratedFDeriv_const_smul_apply (a := t ^ (-s)) hca
  have hLn : ‖L‖ ≤ t⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [hLx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
  have hy : L x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, hLx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht),
      inv_mul_cancel₀ ht.ne']
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, hconst, hcomp, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht _)]
  have hb := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i F (L x))
    (fun _ : Fin i => L)
  have hprod : ∏ _ : Fin i, ‖L‖ ≤ (t⁻¹) ^ i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLn i
  have hKy : ‖iteratedFDeriv ℝ i F (L x)‖ ≤ max K 0 := (hK _ hy).trans (le_max_left _ _)
  have hpow : t ^ (-s - (i : ℝ)) = t ^ (-s) * (t⁻¹) ^ i := by
    rw [Real.rpow_sub ht, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hpow]
  calc t ^ (-s) * ‖(iteratedFDeriv ℝ i F (L x)).compContinuousLinearMap fun _ => L‖
      ≤ t ^ (-s) * (‖iteratedFDeriv ℝ i F (L x)‖ * ∏ _ : Fin i, ‖L‖) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le _)
    _ ≤ t ^ (-s) * (max K 0 * (t⁻¹) ^ i) := by
        gcongr
    _ = max K 0 * (t ^ (-s) * (t⁻¹) ^ i) := by ring

/-- **First-order mean value bound** for `g` `C¹` on an open set containing `[k, k+η]`. -/
theorem abs_sub_le_of_contDiffOn_segment {g : V → ℝ} {U : Set V} (hU : IsOpen U) {n : WithTop ℕ∞}
    (hg : ContDiffOn ℝ n g U) (hn : n ≠ 0) {k η : V} (hseg : segment ℝ k (k + η) ⊆ U) {B : ℝ}
    (hB : ∀ x ∈ segment ℝ k (k + η), ‖iteratedFDeriv ℝ 1 g x‖ ≤ B) :
    |g (k + η) - g k| ≤ B * ‖η‖ := by
  have hd : ∀ x ∈ segment ℝ k (k + η), DifferentiableAt ℝ g x := fun x hx =>
    ((hg.contDiffAt (hU.mem_nhds (hseg hx))).differentiableAt hn)
  have := (convex_segment k (k + η)).norm_image_sub_le_of_norm_fderiv_le hd
    (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact hB x hx)
    (left_mem_segment ℝ k (k + η)) (right_mem_segment ℝ k (k + η))
  simpa [Real.norm_eq_abs] using this

/-- **Second-order Taylor bound on an open set**: `|g(k+η) - g(k) - Dg(k)η| ≤ B‖η‖²` for `g` `C²` on an open set
containing `[k, k+η]` with `‖D²g‖ ≤ B` on the segment. -/
theorem taylor2_bound_on {g : V → ℝ} {U : Set V} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {k η : V}
    (hseg : segment ℝ k (k + η) ⊆ U) {B : ℝ}
    (hB : ∀ x ∈ segment ℝ k (k + η), ‖iteratedFDeriv ℝ 2 g x‖ ≤ B) :
    |g (k + η) - g k - fderiv ℝ g k η| ≤ B * ‖η‖ ^ 2 := by
  have hconv : Convex ℝ (segment ℝ k (k + η)) := convex_segment _ _
  have hk : k ∈ segment ℝ k (k + η) := left_mem_segment _ _ _
  have hkη : k + η ∈ segment ℝ k (k + η) := right_mem_segment _ _ _
  have hca : ∀ x ∈ segment ℝ k (k + η), ContDiffAt ℝ 2 g x := fun x hx =>
    hg.contDiffAt (hU.mem_nhds (hseg hx))
  have hd1 : ∀ x ∈ segment ℝ k (k + η), DifferentiableAt ℝ g x := fun x hx =>
    (hca x hx).differentiableAt (by norm_num)
  have hd2 : ∀ x ∈ segment ℝ k (k + η), DifferentiableAt ℝ (fderiv ℝ g) x := fun x hx =>
    ((hca x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hB' : ∀ x ∈ segment ℝ k (k + η), ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B := by
    intro x hx
    have := hB x hx
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
  have hDg : ∀ x ∈ segment ℝ k (k + η), ‖fderiv ℝ g x - fderiv ℝ g k‖ ≤ B * ‖η‖ := by
    intro x hx
    have := hconv.norm_image_sub_le_of_norm_fderiv_le hd2 hB' hk hx
    have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ g) k)).trans (hB' k hk)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [norm_nonneg η]
  set L := fderiv ℝ g k
  have hh : ∀ x ∈ segment ℝ k (k + η),
      HasFDerivWithinAt (fun y => g y - L y) (fderiv ℝ g x - L) (segment ℝ k (k + η)) x :=
    fun x hx => ((hd1 x hx).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hh hDg hk hkη
  rw [Real.norm_eq_abs, add_sub_cancel_left] at this
  have e : g (k + η) - L (k + η) - (g k - L k) = g (k + η) - g k - L η := by
    rw [map_add]; ring
  rw [e] at this
  calc |g (k + η) - g k - L η| ≤ B * ‖η‖ * ‖η‖ := this
    _ = B * ‖η‖ ^ 2 := by ring

/-- **Symbol bounds are stable under adding a finite combination of symbols**: if `g - ∑ c_i φ_i` has
`‖D^k‖ ≤ C‖ω‖^{-s_R-k}` on `|ω| ≥ 1`, each `φ_i` has `‖D^k φ_i‖ ≤ K_i‖ω‖^{-s-k}` on `|ω| > 1`, all are `C^m` on
`{|ω| > 1}`, `k ≤ m` and `s ≤ s_R`, then `‖D^k g‖ ≤ K‖ω‖^{-s-k}` on `|ω| > 1`. -/
theorem deriv_bound_of_sub_sum {ι : Type*} [Fintype ι] {g : V → ℝ} {φ : ι → V → ℝ} {c : ι → ℝ} {m : WithTop ℕ∞}
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) {s sR : ℝ} (hsR : s ≤ sR)
    (hg : ContDiffOn ℝ m g {ω | 1 < ‖ω‖}) (hφ : ∀ i, ContDiffOn ℝ m (φ i) {ω | 1 < ‖ω‖})
    (hφb : ∀ i, ∃ K, ∀ ω : V, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ k (φ i) ω‖ ≤ K * ‖ω‖ ^ (-s - k))
    (hexp : ∃ C, ∀ ω : V, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k (fun ω => g ω - ∑ i, c i * φ i ω) ω‖ ≤ C * ‖ω‖ ^ (-sR - k)) :
    ∃ K, 0 ≤ K ∧ ∀ ω : V, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ k g ω‖ ≤ K * ‖ω‖ ^ (-s - k) := by
  classical
  choose K hK using hφb
  obtain ⟨C, hC⟩ := hexp
  have hU : IsOpen {ω : V | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨|C| + ∑ i, |c i| * |K i|, by positivity, fun ω hω => ?_⟩
  have hn : {ω : V | 1 < ‖ω‖} ∈ nhds ω := hU.mem_nhds hω
  have hga : ContDiffAt ℝ k g ω := (hg.of_le hk).contDiffAt hn
  have hφa : ∀ i, ContDiffAt ℝ k (φ i) ω := fun i => ((hφ i).of_le hk).contDiffAt hn
  have hca : ∀ i, ContDiffAt ℝ k (fun ω => c i * φ i ω) ω := fun i => contDiffAt_const.mul (hφa i)
  have hPa : ContDiffAt ℝ k (fun ω => ∑ i, c i * φ i ω) ω :=
    ContDiffAt.sum (fun i _ => hca i)
  have hsplit : g = (fun ω => g ω - ∑ i, c i * φ i ω) + (fun ω => ∑ i, c i * φ i ω) := by
    funext x; simp
  have hD : iteratedFDeriv ℝ k g ω = iteratedFDeriv ℝ k (fun ω => g ω - ∑ i, c i * φ i ω) ω +
      ∑ i, c i • iteratedFDeriv ℝ k (φ i) ω := by
    conv_lhs => rw [hsplit]
    rw [iteratedFDeriv_add_apply (hga.sub hPa) hPa, iteratedFDeriv_fun_sum_apply (fun i _ => hca i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := iteratedFDeriv_const_smul_apply (a := c i) (hφa i)
    rw [← this]; rfl
  have h1 : 1 ≤ ‖ω‖ := hω.le
  have hmono : ‖ω‖ ^ (-sR - k) ≤ ‖ω‖ ^ (-s - k) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hpos : 0 ≤ ‖ω‖ ^ (-s - k) := Real.rpow_nonneg (norm_nonneg _) _
  rw [hD]
  calc ‖iteratedFDeriv ℝ k (fun ω => g ω - ∑ i, c i * φ i ω) ω + ∑ i, c i • iteratedFDeriv ℝ k (φ i) ω‖
      ≤ ‖iteratedFDeriv ℝ k (fun ω => g ω - ∑ i, c i * φ i ω) ω‖ +
          ∑ i, ‖c i • iteratedFDeriv ℝ k (φ i) ω‖ := (norm_add_le _ _).trans
        (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ |C| * ‖ω‖ ^ (-s - k) + ∑ i, (|c i| * |K i|) * ‖ω‖ ^ (-s - k) := by
        gcongr with i
        · exact (hC ω h1).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
            (Real.rpow_nonneg (norm_nonneg _) _)).trans (mul_le_mul_of_nonneg_left hmono (abs_nonneg _)))
        · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hK i ω hω).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) hpos)) (abs_nonneg _)
    _ = (|C| + ∑ i, |c i| * |K i|) * ‖ω‖ ^ (-s - k) := by rw [add_mul, Finset.sum_mul]

/-- On `[ω, ω+ζ]` with `‖ω‖ ≥ 4`, `‖ζ‖ ≤ (1+‖ω‖)/2`: every point has norm `≥ (1+‖ω‖)/5 > 1`. -/
lemma norm_ge_of_mem_segment_half {ω ζ x : V} (hω : 4 ≤ ‖ω‖) (hζ : ‖ζ‖ ≤ (1 + ‖ω‖) / 2)
    (hx : x ∈ segment ℝ ω (ω + ζ)) : (1 + ‖ω‖) / 5 ≤ ‖x‖ ∧ 1 < ‖x‖ := by
  have h1 : ‖x - ω‖ ≤ ‖ζ‖ := by simpa using norm_sub_le_of_mem_segment hx
  have h2 : ‖ω‖ - ‖x - ω‖ ≤ ‖x‖ := by
    have := norm_sub_norm_le ω (ω - x)
    rw [sub_sub_cancel] at this
    rw [norm_sub_rev] at this; linarith
  constructor <;> linarith

/-- **Lipschitz bound at the order of the symbol** from a first-derivative bound on `{|ω| > 1}`:
`|g(ω+ζ) - g(ω)| ≤ A‖ζ‖(1+‖ω‖)^{-s-1}` for `‖ω‖ ≥ 4`, `‖ζ‖ ≤ (1+‖ω‖)/2`. -/
theorem lip_order_of_deriv_bound {g : V → ℝ} {m : WithTop ℕ∞} (hm : m ≠ 0)
    (hg : ContDiffOn ℝ m g {ω | 1 < ‖ω‖}) {s K : ℝ} (hs : 0 ≤ s + 1) (hK0 : 0 ≤ K)
    (hK : ∀ ω : V, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ 1 g ω‖ ≤ K * ‖ω‖ ^ (-s - 1)) :
    ∀ ω ζ : V, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |g (ω + ζ) - g ω| ≤ (K * 5 ^ (s + 1)) * ‖ζ‖ * (1 + ‖ω‖) ^ (-(s + 1)) := by
  intro ω ζ hω hζ
  have hU : IsOpen {ω : V | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hseg : segment ℝ ω (ω + ζ) ⊆ {ω : V | 1 < ‖ω‖} := fun x hx =>
    (norm_ge_of_mem_segment_half hω hζ hx).2
  have hb : ∀ x ∈ segment ℝ ω (ω + ζ), ‖iteratedFDeriv ℝ 1 g x‖ ≤
      (K * 5 ^ (s + 1)) * (1 + ‖ω‖) ^ (-(s + 1)) := by
    intro x hx
    obtain ⟨h5, h1⟩ := norm_ge_of_mem_segment_half hω hζ hx
    refine (hK x h1).trans ?_
    have hp : ‖x‖ ^ (-s - 1) ≤ ((1 + ‖ω‖) / 5) ^ (-(s + 1)) := by
      rw [show -s - 1 = -(s + 1) by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5),
      div_inv_eq_mul] at hp
    calc K * ‖x‖ ^ (-s - 1) ≤ K * ((1 + ‖ω‖) ^ (-(s + 1)) * 5 ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hp hK0
      _ = _ := by ring
  have := abs_sub_le_of_contDiffOn_segment hU hg hm hseg hb
  linarith

/-- **Second-order Taylor bound at the order of the symbol** from a second-derivative bound on `{|ω| > 1}`:
`|g(ω+ζ) - g(ω) - Dg(ω)ζ| ≤ A‖ζ‖²(1+‖ω‖)^{-s-2}` for `‖ω‖ ≥ 4`, `‖ζ‖ ≤ (1+‖ω‖)/2`. -/
theorem taylor2_order_of_deriv_bound {g : V → ℝ} (hg : ContDiffOn ℝ 2 g {ω | 1 < ‖ω‖}) {s K : ℝ}
    (hs : 0 ≤ s + 2) (hK0 : 0 ≤ K)
    (hK : ∀ ω : V, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ 2 g ω‖ ≤ K * ‖ω‖ ^ (-s - 2)) :
    ∀ ω ζ : V, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |g (ω + ζ) - g ω - fderiv ℝ g ω ζ| ≤ (K * 5 ^ (s + 2)) * ‖ζ‖ ^ 2 * (1 + ‖ω‖) ^ (-(s + 2)) := by
  intro ω ζ hω hζ
  have hU : IsOpen {ω : V | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hseg : segment ℝ ω (ω + ζ) ⊆ {ω : V | 1 < ‖ω‖} := fun x hx =>
    (norm_ge_of_mem_segment_half hω hζ hx).2
  have hb : ∀ x ∈ segment ℝ ω (ω + ζ), ‖iteratedFDeriv ℝ 2 g x‖ ≤
      (K * 5 ^ (s + 2)) * (1 + ‖ω‖) ^ (-(s + 2)) := by
    intro x hx
    obtain ⟨h5, h1⟩ := norm_ge_of_mem_segment_half hω hζ hx
    refine (hK x h1).trans ?_
    have hp : ‖x‖ ^ (-s - 2) ≤ ((1 + ‖ω‖) / 5) ^ (-(s + 2)) := by
      rw [show -s - 2 = -(s + 2) by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5),
      div_inv_eq_mul] at hp
    calc K * ‖x‖ ^ (-s - 2) ≤ K * ((1 + ‖ω‖) ^ (-(s + 2)) * 5 ^ (s + 2)) :=
          mul_le_mul_of_nonneg_left hp hK0
      _ = _ := by ring
  have := taylor2_bound_on hU hg hseg hb
  calc _ ≤ _ := this
    _ = _ := by ring

end GaussianLean
