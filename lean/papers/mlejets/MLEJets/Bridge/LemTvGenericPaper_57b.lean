import MLEJets.Bridge.L2Symb_57b
import MLEJets.KLMain

/-!
# `lem:tv-generic` (supp/tool_test.tex) on `H = L²(ν) ⊕ ℂ^β`, with `lem:lower`

No finite matrices: `V ⊂ H` is any finite-dimensional subspace, symbols are real functions with `gw₁ ∈ L²(ν)`, `w ∈ V`, not
necessarily bounded; `tr{Π(g⊕0)Π(g⊕0)}` is the trace of the square of the compression on `V` (`trSq_57b`), operator norms are
operator norms of `ℓ²(𝒦) → H`, `ℓ²(𝒦) → ℓ²(𝒦)`.

* `TestVec_57b`: hypothesis (1); `U_k = (r_k^{1/2}u_k, w_k)` = `testU_57b`;
* `eK_57b`, `dK_57b`, `sigK_57b`: `e_k(g)`, `d_k(g)`, `σ_k(g)`; `eK_props_57b`, `dK_props_57b`: subadditive, absolutely
  homogeneous, zero for constant `g`;
* **`lem_tv_generic_paper_57b`**: (a), (b), (c).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open MeasureTheory
open GaussianLean.R1 (kappaU kl_b_scalar)
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {β : Type*} [Fintype β] {K : Type*} [Fintype K]

/-- `U_k = (r_k^{1/2}u_k, w_k)`. -/
def testU_57b (r : K → ℝ) (u : K → Lp ℂ 2 ν) (w : K → EuclideanSpace ℂ β) (k : K) : HS_57b ν β :=
  WithLp.toLp 2 (((√(r k) : ℝ) : ℂ) • u k, w k)

/-- **Hypothesis (1) of `lem:tv-generic`** (Structure): `U_k ∈ V` unit, `u_k` unit, `r_k ∈ (0,1]`,
`|∑c_kr_k^{-1/2}w_k| ≤ ε_W|c|`. (Without noise: `w_k = 0`, `r_k = 1`, `ε_W = 0`.) -/
structure TestVec_57b (V : Submodule ℂ (HS_57b ν β)) (r : K → ℝ) (u : K → Lp ℂ 2 ν) (w : K → EuclideanSpace ℂ β)
    (εW : ℝ) : Prop where
  mem : ∀ k, testU_57b r u w k ∈ V
  unit : ∀ k, ‖testU_57b r u w k‖ = 1
  uunit : ∀ k, ‖u k‖ = 1
  r_pos : ∀ k, 0 < r k
  r_le : ∀ k, r k ≤ 1
  εW_nonneg : 0 ≤ εW
  noise : ∀ c : EuclideanSpace ℂ K, ‖∑ k, (c k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k‖ ≤ εW * ‖c‖

/-- `‖φ‖_{L²(ν)}` of a function. -/
def nrm_57b (ν : Measure Ω) (φ : Ω → ℂ) : ℝ := (eLpNorm φ 2 ν).toReal

/-- `σ_k(g) = ⟨gu_k,u_k⟩ = ∫g|u_k|²dν`. -/
def sigK_57b (g : Ω → ℝ) (u : Lp ℂ 2 ν) : ℝ := ∫ ω, g ω * ‖u ω‖ ^ 2 ∂ν

/-- `e_k(g) = |⟨(g-g(k))ũ_k,ũ_k⟩|`. -/
def eK_57b (g : Ω → ℝ) (gk : ℝ) (ut : Lp ℂ 2 ν) : ℝ := |∫ ω, (g ω - gk) * ‖ut ω‖ ^ 2 ∂ν|

/-- `d_k(g) = ‖(g-g(k))δ_k‖ + ‖(g-g(k))ũ_k‖‖δ_k‖`, `δ_k = u_k - ũ_k`. -/
def dK_57b (g : Ω → ℝ) (gk : ℝ) (u ut : Lp ℂ 2 ν) : ℝ :=
  nrm_57b ν (mulF_57b (fun ω => g ω - gk) ⇑(u - ut)) + nrm_57b ν (mulF_57b (fun ω => g ω - gk) ⇑ut) * ‖u - ut‖

lemma memLp_mul_sub_57b {g : Ω → ℝ} {φ : Lp ℂ 2 ν} (h : MemLp (mulF_57b g φ) 2 ν) (a : ℝ) :
    MemLp (mulF_57b (fun ω => g ω - a) φ) 2 ν := by
  refine (h.sub ((Lp.memLp φ).const_mul (a : ℂ))).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulF_57b, Pi.sub_apply]; push_cast; ring

lemma memLp_mul_diff_57b {g : Ω → ℝ} {φ ψ : Lp ℂ 2 ν} (h : MemLp (mulF_57b g φ) 2 ν) (h' : MemLp (mulF_57b g ψ) 2 ν) :
    MemLp (mulF_57b g ⇑(φ - ψ)) 2 ν := by
  refine (h.sub h').ae_eq ?_
  filter_upwards [Lp.coeFn_sub φ ψ] with ω hω
  simp only [mulF_57b, Pi.sub_apply, hω]; ring

lemma nrm_mul_57b {g : Ω → ℝ} {φ : Lp ℂ 2 ν} (h : MemLp (mulF_57b g φ) 2 ν) :
    nrm_57b ν (mulF_57b g φ) = ‖mulL_57b g φ‖ := by
  rw [mulL_57b, dite_eq_left h, Lp.norm_toLp, nrm_57b]

lemma int_mul_sq_57b {g : Ω → ℝ} {φ : Lp ℂ 2 ν} (h : MemLp (mulF_57b g φ) 2 ν) :
    Integrable (fun ω => g ω * ‖φ ω‖ ^ 2) ν := by
  have h1 := (h.integrable_mul (Lp.memLp φ).star).re
  refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulF_57b, Pi.mul_apply, Pi.star_apply, RCLike.star_def]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

lemma inner_mulL_57b {g : Ω → ℝ} {φ : Lp ℂ 2 ν} (h : MemLp (mulF_57b g φ) 2 ν) :
    ⟪φ, mulL_57b g φ⟫_ℂ = ((∫ ω, g ω * ‖φ ω‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [mulL_coe_57b h] with ω hω
  rw [hω, RCLike.inner_apply, mulF_57b, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

lemma int_norm_sq_57b (φ : Lp ℂ 2 ν) : ∫ ω, ‖φ ω‖ ^ 2 ∂ν = ‖φ‖ ^ 2 := by
  have h : MemLp (mulF_57b (fun _ => (1 : ℝ)) φ) 2 ν := by
    refine (Lp.memLp φ).ae_eq (Filter.Eventually.of_forall fun ω => ?_); simp [mulF_57b]
  have h1 := inner_mulL_57b h
  have e : mulL_57b (fun _ => (1 : ℝ)) φ = φ := by
    refine Lp.ext ?_
    filter_upwards [mulL_coe_57b h] with ω hω; rw [hω]; simp [mulF_57b]
  rw [e, inner_self_eq_norm_sq_to_K] at h1
  simp only [one_mul] at h1
  have h2 : (((‖φ‖ ^ 2 : ℝ)) : ℂ) = ((∫ ω, ‖φ ω‖ ^ 2 ∂ν : ℝ) : ℂ) := by rw [← h1]; push_cast; rfl
  exact (Complex.ofReal_injective h2).symm

/-- **`|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)`**. -/
theorem sigK_sub_le_57b {g : Ω → ℝ} (gk : ℝ) {u ut : Lp ℂ 2 ν} (hu : ‖u‖ = 1) (h : MemLp (mulF_57b g u) 2 ν)
    (h' : MemLp (mulF_57b g ut) 2 ν) : |sigK_57b g u - gk| ≤ eK_57b g gk ut + dK_57b g gk u ut := by
  set X : Ω → ℝ := fun ω => g ω - gk
  have hA := memLp_mul_sub_57b h gk
  have hB := memLp_mul_sub_57b h' gk
  have hD := memLp_mul_diff_57b hA hB
  have eD : mulL_57b X (u - ut) = mulL_57b X u - mulL_57b X ut := by
    refine Lp.ext ?_
    filter_upwards [mulL_coe_57b hA, mulL_coe_57b hB, mulL_coe_57b hD, Lp.coeFn_sub u ut,
      Lp.coeFn_sub (mulL_57b X u) (mulL_57b X ut)] with ω h1 h2 h3 h4 h5
    rw [h3, h5, Pi.sub_apply, h1, h2]; simp only [mulF_57b, h4, Pi.sub_apply]; ring
  have e1 : ((sigK_57b g u - gk : ℝ) : ℂ) = ⟪u, mulL_57b X u⟫_ℂ := by
    rw [inner_mulL_57b hA]
    congr 1
    have hi := int_mul_sq_57b h
    have hi2 : Integrable (fun ω => gk * ‖u ω‖ ^ 2) ν :=
      ((Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul gk
    simp only [sub_mul]
    rw [integral_sub hi hi2, integral_const_mul, int_norm_sq_57b, hu, sigK_57b]; ring
  have e2 : ⟪u, mulL_57b X u⟫_ℂ = ⟪ut, mulL_57b X ut⟫_ℂ + ⟪u, mulL_57b X (u - ut)⟫_ℂ + ⟪u - ut, mulL_57b X ut⟫_ℂ := by
    rw [eD, inner_sub_right, inner_sub_left]; ring
  have h1 : |sigK_57b g u - gk| = ‖⟪u, mulL_57b X u⟫_ℂ‖ := by rw [← e1, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, e2, eK_57b, dK_57b, nrm_mul_57b hD, nrm_mul_57b hB]
  have h2 : ‖⟪ut, mulL_57b X ut⟫_ℂ‖ = |∫ ω, X ω * ‖ut ω‖ ^ 2 ∂ν| := by
    rw [inner_mulL_57b hB, Complex.norm_real, Real.norm_eq_abs]
  have h3 := norm_inner_le_norm (𝕜 := ℂ) u (mulL_57b X (u - ut))
  have h4 := norm_inner_le_norm (𝕜 := ℂ) (u - ut) (mulL_57b X ut)
  rw [hu, one_mul] at h3
  calc _ ≤ ‖⟪ut, mulL_57b X ut⟫_ℂ‖ + ‖⟪u, mulL_57b X (u - ut)⟫_ℂ‖ + ‖⟪u - ut, mulL_57b X ut⟫_ℂ‖ := norm_add₃_le
    _ ≤ _ := by rw [h2]; linarith

/-- `e_k` is subadditive, absolutely homogeneous, and zero for constant `g`. -/
theorem eK_props_57b {g g' : Ω → ℝ} (gk gk' : ℝ) {ut : Lp ℂ 2 ν} (h : MemLp (mulF_57b g ut) 2 ν)
    (h' : MemLp (mulF_57b g' ut) 2 ν) (a : ℝ) :
    eK_57b (fun ω => g ω + g' ω) (gk + gk') ut ≤ eK_57b g gk ut + eK_57b g' gk' ut ∧
      eK_57b (fun ω => a * g ω) (a * gk) ut = |a| * eK_57b g gk ut ∧ eK_57b (fun _ => a) a ut = 0 := by
  refine ⟨?_, ?_, by simp [eK_57b]⟩
  · unfold eK_57b
    have e : ∀ ω, (g ω + g' ω - (gk + gk')) * ‖ut ω‖ ^ 2 = (g ω - gk) * ‖ut ω‖ ^ 2 + (g' ω - gk') * ‖ut ω‖ ^ 2 :=
      fun ω => by ring
    simp only [e]
    rw [integral_add (int_mul_sq_57b (memLp_mul_sub_57b h gk)) (int_mul_sq_57b (memLp_mul_sub_57b h' gk'))]
    exact abs_add_le _ _
  · unfold eK_57b
    have e : ∀ ω, (a * g ω - a * gk) * ‖ut ω‖ ^ 2 = a * ((g ω - gk) * ‖ut ω‖ ^ 2) := fun ω => by ring
    simp only [e]
    rw [integral_const_mul, abs_mul]

lemma nrm_add_le_57b {φ ψ : Ω → ℂ} (h : MemLp φ 2 ν) (h' : MemLp ψ 2 ν) :
    nrm_57b ν (fun ω => φ ω + ψ ω) ≤ nrm_57b ν φ + nrm_57b ν ψ := by
  unfold nrm_57b
  rw [← ENNReal.toReal_add h.eLpNorm_ne_top h'.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h.eLpNorm_ne_top, h'.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

lemma nrm_const_mul_57b (a : ℝ) (φ : Ω → ℂ) : nrm_57b ν (fun ω => (a : ℂ) * φ ω) = |a| * nrm_57b ν φ := by
  unfold nrm_57b
  have := eLpNorm_const_smul (a : ℂ) φ 2 ν
  rw [show (fun ω => (a : ℂ) * φ ω) = (a : ℂ) • φ from rfl, this, ENNReal.toReal_mul]
  simp

/-- `d_k` is subadditive, absolutely homogeneous, and zero for constant `g`. -/
theorem dK_props_57b {g g' : Ω → ℝ} (gk gk' : ℝ) {u ut : Lp ℂ 2 ν} (h : MemLp (mulF_57b g u) 2 ν)
    (ht : MemLp (mulF_57b g ut) 2 ν) (h' : MemLp (mulF_57b g' u) 2 ν) (ht' : MemLp (mulF_57b g' ut) 2 ν) (a : ℝ) :
    dK_57b (fun ω => g ω + g' ω) (gk + gk') u ut ≤ dK_57b g gk u ut + dK_57b g' gk' u ut ∧
      dK_57b (fun ω => a * g ω) (a * gk) u ut = |a| * dK_57b g gk u ut ∧ dK_57b (fun _ => a) a u ut = 0 := by
  have e : ∀ φ : Ω → ℂ, mulF_57b (fun ω => g ω + g' ω - (gk + gk')) φ =
      fun ω => mulF_57b (fun ω => g ω - gk) φ ω + mulF_57b (fun ω => g' ω - gk') φ ω := fun φ => by
    funext ω; simp only [mulF_57b]; push_cast; ring
  have e2 : ∀ φ : Ω → ℂ, mulF_57b (fun ω => a * g ω - a * gk) φ = fun ω => (a : ℂ) * mulF_57b (fun ω => g ω - gk) φ ω :=
    fun φ => by funext ω; simp only [mulF_57b]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold dK_57b
    simp only [e]
    have h1 := nrm_add_le_57b (memLp_mul_diff_57b (memLp_mul_sub_57b h gk) (memLp_mul_sub_57b ht gk))
      (memLp_mul_diff_57b (memLp_mul_sub_57b h' gk') (memLp_mul_sub_57b ht' gk'))
    have h2 := mul_le_mul_of_nonneg_right (nrm_add_le_57b (memLp_mul_sub_57b ht gk) (memLp_mul_sub_57b ht' gk'))
      (norm_nonneg (u - ut))
    linarith
  · unfold dK_57b; simp only [e2, nrm_const_mul_57b]; ring
  · have e3 : ∀ φ : Ω → ℂ, mulF_57b (fun _ => a - a) φ = fun _ => 0 := fun φ => by funext ω; simp [mulF_57b]
    unfold dK_57b nrm_57b
    rw [e3, e3]; simp

section Generic

variable {V : Submodule ℂ (HS_57b ν β)} {r : K → ℝ} {u : K → Lp ℂ 2 ν} {w : K → EuclideanSpace ℂ β} {εW : ℝ}

lemma TestVec_57b.r_eq (h : TestVec_57b V r u w εW) (k : K) : r k + ‖w k‖ ^ 2 = 1 := by
  have h1 := norm_sq_57b (testU_57b r u w k)
  rw [h.unit, one_pow, int_norm_sq_57b] at h1
  have h2 : ‖(testU_57b r u w k).fst‖ ^ 2 = r k := by
    show ‖((√(r k) : ℝ) : ℂ) • u k‖ ^ 2 = r k
    rw [norm_smul, h.uunit, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h.r_pos k).le]
  rw [h2] at h1
  exact h1.symm

/-- (a), first claim: `r_k ≥ (1+ε_W²)⁻¹`, `1-r_k ≤ ε_W²`. -/
theorem TestVec_57b.r_ge (h : TestVec_57b V r u w εW) (k : K) : (1 + εW ^ 2)⁻¹ ≤ r k ∧ 1 - r k ≤ εW ^ 2 := by
  classical
  have h1 := h.noise (EuclideanSpace.single k (1 : ℂ))
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)] at h1
  have hr := h.r_pos k
  have hs : 0 < √(r k) := Real.sqrt_pos.2 hr
  have h2 : (√(r k))⁻¹ * ‖w k‖ ≤ εW := by
    simpa [norm_smul, abs_of_pos hs] using h1
  have h3 : ‖w k‖ ^ 2 ≤ εW ^ 2 * r k := by
    have h4 : ‖w k‖ ≤ εW * √(r k) := by rwa [inv_mul_eq_div, div_le_iff₀ hs] at h2
    have := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rwa [mul_pow, Real.sq_sqrt hr.le] at this
  have h5 := h.r_eq k
  have h6 := h.r_le k
  refine ⟨?_, by nlinarith [sq_nonneg εW]⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith

/-- (a), second claim: `‖G_U‖_op ≤ (‖G̃‖_op^{1/2} + ε_U + ε_W)²`. -/
theorem TestVec_57b.gram_le (h : TestVec_57b V r u w εW) (ut : K → Lp ℂ 2 ν) :
    ‖gramOp_57b (testU_57b r u w)‖ ≤ (√‖gramOp_57b ut‖ + ‖syn_57b u - syn_57b ut‖ + εW) ^ 2 := by
  rw [norm_gramOp_57b, sqrt_gramOp_57b]
  have hA : ‖syn_57b u‖ ≤ ‖syn_57b ut‖ + ‖syn_57b u - syn_57b ut‖ := by
    simpa using norm_add_le (syn_57b ut) (syn_57b u - syn_57b ut)
  refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (add_le_add_left hA εW)) 2
  have hεW := h.εW_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
  set c' : EuclideanSpace ℂ K := WithLp.toLp 2 fun k => c k * ((√(r k) : ℝ) : ℂ) with hc'
  have hcc : ‖c'‖ ≤ ‖c‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
    have h1 : ‖c' k‖ = ‖c k‖ * √(r k) := by
      show ‖c k * ((√(r k) : ℝ) : ℂ)‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1, mul_pow, Real.sq_sqrt (h.r_pos k).le]
    exact mul_le_of_le_one_right (sq_nonneg _) (h.r_le k)
  have hs : ∀ k, ((√(r k) : ℝ) : ℂ) ≠ 0 := fun k => by
    exact_mod_cast (Real.sqrt_pos.2 (h.r_pos k)).ne'
  have e : syn_57b (testU_57b r u w) c =
      WithLp.toLp 2 (syn_57b u c', ∑ k, (c' k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k) := by
    rw [syn_apply_57b, syn_apply_57b]
    have e1 : (∑ k, c k • testU_57b r u w k).fst = ∑ k, c' k • u k := by
      rw [show (∑ k, c k • testU_57b r u w k).fst = ∑ k, (c k • testU_57b r u w k).fst from
        map_sum (WithLp.fstₗ 2 ℂ (Lp ℂ 2 ν) (EuclideanSpace ℂ β)) _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      show c k • (((√(r k) : ℝ) : ℂ) • u k) = (c k * ((√(r k) : ℝ) : ℂ)) • u k
      rw [smul_smul]
    have e2 : (∑ k, c k • testU_57b r u w k).snd = ∑ k, (c' k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k := by
      rw [show (∑ k, c k • testU_57b r u w k).snd = ∑ k, (c k • testU_57b r u w k).snd from
        map_sum (WithLp.sndₗ 2 ℂ (Lp ℂ 2 ν) (EuclideanSpace ℂ β)) _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      show c k • w k = (c k * ((√(r k) : ℝ) : ℂ) * ((√(r k) : ℝ) : ℂ)⁻¹) • w k
      rw [mul_assoc, mul_inv_cancel₀ (hs k), mul_one]
    rw [← e1, ← e2]; rfl
  rw [e]
  have h1 := (syn_57b u).le_opNorm c'
  have h2 := h.noise c'
  have h3 : ‖(WithLp.toLp 2 (syn_57b u c', ∑ k, (c' k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k) : HS_57b ν β)‖ ≤
      ‖syn_57b u c'‖ + ‖∑ k, (c' k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    show ‖syn_57b u c'‖ ^ 2 + ‖∑ k, (c' k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k‖ ^ 2 ≤ _
    nlinarith [mul_nonneg (norm_nonneg (syn_57b u c')) (norm_nonneg (∑ k, (c' k * ((√(r k) : ℝ) : ℂ)⁻¹) • w k))]
  have h4 := mul_le_mul_of_nonneg_left hcc (norm_nonneg (syn_57b u))
  have h5 := mul_le_mul_of_nonneg_left hcc hεW
  rw [add_mul]; linarith

lemma mem_testU_57b (h : TestVec_57b V r u w εW) {g : Ω → ℝ} (hg : Adm_57b V g) (k : K) :
    MemLp (mulF_57b g (u k)) 2 ν := by
  have h1 := (hg _ (h.mem k)).const_mul (((√(r k) : ℝ) : ℂ)⁻¹)
  refine h1.ae_eq ?_
  have hs : ((√(r k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (h.r_pos k)).ne'
  filter_upwards [Lp.coeFn_smul (((√(r k) : ℝ) : ℂ)) (u k)] with ω hω
  simp only [mulF_57b]
  show ((√(r k) : ℝ) : ℂ)⁻¹ * ((g ω : ℂ) * (((√(r k) : ℝ) : ℂ) • u k) ω) = _
  rw [hω, Pi.smul_apply, smul_eq_mul]; field_simp

/-- (b), first claim: `⟨GU_k,U_k⟩ = r_kσ_k(g) + c(1-r_k)`. -/
theorem TestVec_57b.quad (h : TestVec_57b V r u w εW) {g : Ω → ℝ} (hg : Adm_57b V g) (c : ℝ) (k : K) :
    ⟪testU_57b r u w k, symOp_57b V g c ⟨testU_57b r u w k, h.mem k⟩⟫_ℂ =
      ((r k * sigK_57b g (u k) + c * (1 - r k) : ℝ) : ℂ) := by
  have h1 := quad_symOp_57b hg c ⟨testU_57b r u w k, h.mem k⟩
  rw [h1]
  congr 2
  · unfold sigK_57b
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (((√(r k) : ℝ) : ℂ)) (u k)] with ω hω
    show g ω * ‖(((√(r k) : ℝ) : ℂ) • u k) ω‖ ^ 2 = _
    rw [hω, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h.r_pos k).le]
    ring
  · congr 1
    show ‖w k‖ ^ 2 = _
    linarith [h.r_eq k]

/-- **`lem:tv-generic`** (supp/tool_test.tex). `V ⊂ L²(ν) ⊕ ℂ^β` finite-dimensional; (1) `TestVec_57b`; (2) `ũ_k` unit vectors
of `L²(ν)`, `G̃` their Gram matrix, `ε_U = ‖U - Ũ‖_op`; (3) `g` a real function with `gw₁ ∈ L²(ν)` for `w ∈ V` (so
`gu_k ∈ L²(ν)`) and `gũ_k ∈ L²(ν)`; `gval k` its value `g(k)`.
(a) `r_k ≥ (1+ε_W²)⁻¹`, `‖G_U‖_op ≤ (‖G̃‖_op^{1/2}+ε_U+ε_W)²`;
(b) for `G = g ⊕ cI`: `⟨GU_k,U_k⟩ = r_kσ_k(g) + c(1-r_k)`, `1-r_k ≤ ε_W²`, `|σ_k(g)-g(k)| ≤ e_k(g)+d_k(g)`;
(c) `tr{Π(g⊕0)Π(g⊕0)} ≥ κ_U{(1-η)∑g(k)² - η⁻¹∑(σ_k(g)-g(k))²}`, `κ_U = (1+ε_W²)⁻²(‖G̃‖_op^{1/2}+ε_U+ε_W)⁻²`. -/
theorem lem_tv_generic_paper_57b [FiniteDimensional ℂ V] (h : TestVec_57b V r u w εW) (ut : K → Lp ℂ 2 ν)
    (_hut : ∀ k, ‖ut k‖ = 1) :
    ((∀ k, (1 + εW ^ 2)⁻¹ ≤ r k) ∧
      ‖gramOp_57b (testU_57b r u w)‖ ≤ (√‖gramOp_57b ut‖ + ‖syn_57b u - syn_57b ut‖ + εW) ^ 2) ∧
    ∀ g : Ω → ℝ, Adm_57b V g → (∀ k, MemLp (mulF_57b g (ut k)) 2 ν) → ∀ gval : K → ℝ,
      (∀ (c : ℝ) (k : K), ⟪testU_57b r u w k, symOp_57b V g c ⟨testU_57b r u w k, h.mem k⟩⟫_ℂ =
          ((r k * sigK_57b g (u k) + c * (1 - r k) : ℝ) : ℂ) ∧ 1 - r k ≤ εW ^ 2 ∧
        |sigK_57b g (u k) - gval k| ≤ eK_57b g (gval k) (ut k) + dK_57b g (gval k) (u k) (ut k)) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        kappaU εW ‖syn_57b u - syn_57b ut‖ ‖gramOp_57b ut‖ *
          ((1 - η) * ∑ k, gval k ^ 2 - η⁻¹ * ∑ k, (sigK_57b g (u k) - gval k) ^ 2) ≤ trSq_57b (symOp_57b V g 0) := by
  refine ⟨⟨fun k => (h.r_ge k).1, h.gram_le ut⟩, fun g hg hgt gval => ⟨fun c k => ⟨h.quad hg c k, (h.r_ge k).2,
    sigK_sub_le_57b _ (h.uunit k) (mem_testU_57b h hg k) (hgt k)⟩, fun η hη hη1 => ?_⟩⟩
  set A := √‖gramOp_57b ut‖ + ‖syn_57b u - syn_57b ut‖ + εW
  have hS := symm_symOp_57b hg 0
  have hl := lower_57b hS (fun k => ⟨testU_57b r u w k, h.mem k⟩) (fun k => h.unit k) (g := A ^ 2) (Or.inl (h.gram_le ut))
  refine le_trans ?_ hl
  have hκ : kappaU εW ‖syn_57b u - syn_57b ut‖ ‖gramOp_57b ut‖ = (A ^ 2)⁻¹ * ((1 + εW ^ 2) ^ 2)⁻¹ := by
    rw [kappaU]; simp only [A]; ring
  rw [hκ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : (1 - η) * ∑ k, gval k ^ 2 - η⁻¹ * ∑ k, (sigK_57b g (u k) - gval k) ^ 2 =
      ∑ k, ((1 - η) * gval k ^ 2 - η⁻¹ * (sigK_57b g (u k) - gval k) ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [h.quad hg 0 k, Complex.ofReal_re, zero_mul, add_zero]
  set σ := sigK_57b g (u k)
  have hsq := GaussianLean.sq_add_ge (gval k) (σ - gval k) η hη
  rw [add_sub_cancel, div_eq_inv_mul] at hsq
  have hr2 : ((1 + εW ^ 2) ^ 2)⁻¹ ≤ r k ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.2 (by positivity : (0 : ℝ) < 1 + εW ^ 2)).le (h.r_ge k).1 2
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _))

end Generic

end MLEJets.TV57b

#print axioms MLEJets.TV57b.lem_tv_generic_paper_57b
