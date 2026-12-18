import MLEJets.Bridge.P3FoldCovAB
import GaussianLean.Elementary.FDerivParamSub
import GaussianLean.Lattice.FoldQuotient
import GaussianLean.Lattice.FoldSumV
import GaussianLean.Lattice.GridGeometry
import MLEJets.GridTaper.FoldGridHyp
import MLEJets.GridEnvelopes
/-!
# Part 3: the symbol `r_θ` of `lem:pc-K` on the box `Θ` (folded model, Assumptions A–B on `Θ'`)

`r_u = f_{θ,h}/f_{θ₀,h} - 1`, `θ = θ₀ + Δₙu`, for `u ∈ Uₙ = Δₙ⁻¹(Θ - θ₀)`, `Θ = ∏_b [lo_b, hi_b]` a box with
`Θ × {η₀} ⊆ Θ'`. Steps:

* `P3AssB2On`: (B2) of Assumption B on all of `Θ'` (`supp/part3.tex` l. 36: "for all `θ ∈ Θ'`").
* `step_bounds`: along a coordinate segment `p + τδe_a ⊆ Θ'`, `g = f_{p+δe_a} - f_p` has `|g| ≤ |δ|AK₀w_af₀` (mean
  value, (B1)) and `‖∇_ωg‖ ≤ |δ|A_ωK₀w_aw₁f₀` (`norm_fderiv_sub_le_of_param`, (B2); no symmetry of mixed derivatives),
  `K₀ = C/c'` from Assumption A.
* `boxPath`: the coordinate path from `θ₀` to `θ` (coordinates switched on one at a time), inside the box.
* `foldDiff_path`: `(f_θ)_h - (f_{θ₀})_h = ∑_a (g_a)_h`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology GaussianLean GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.Skeleton

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- The coordinate direction `e_a` of `ϑ` in `ℝ^q × ℝ^r`. -/
noncomputable def eDir (r : ℕ) (a : Fin q) : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))

/-- **(B2) of Assumption B on all of `Θ'`**: `f_θ` and `∂_af_θ` are `C¹` in `ω` with
`|∇_ωf_θ| ≤ A_ω(1+|ω|)^{-1}f_θ`, `|∇_ω∂_af_θ| ≤ A_ωw_a(1+|ω|)^{-1}f_θ`, for every `θ ∈ Θ'`. -/
structure P3AssB2On (f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (Aω : ℝ) : Prop where
  Aω_nonneg : 0 ≤ Aω
  hf : ∀ p ∈ M.Θ', ∀ η, HasFDerivAt (M.fθ p) (f' p η) η
  hf' : ∀ p ∈ M.Θ', ∀ η, ‖f' p η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ p η
  hd : ∀ p ∈ M.Θ', ∀ a η, HasFDerivAt (M.dθ p a) (d' p a η) η
  hd' : ∀ p ∈ M.Θ', ∀ a η, ‖d' p a η‖ ≤
    Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ p η

/-- The lower constant `c' = c(max 1 √d)^{-s}` of the sup-norm form of Assumption A. -/
noncomputable def cLo : ℝ := M.c * (max 1 √d) ^ (-M.s)

lemma cLo_pos : 0 < M.cLo :=
  mul_pos M.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)

/-- `K₀ = C/c'`. -/
noncomputable def K0 : ℝ := M.C / M.cLo

lemma K0_nonneg : 0 ≤ M.K0 := div_nonneg M.C_nonneg M.cLo_pos.le

/-- `C(1+|η|)^{-s} ≤ K₀f_b(η)` for `b ∈ Θ'`. -/
lemma hi_le_K0 {b} (hb : b ∈ M.Θ') (η : Fin d → ℝ) : M.C * (1 + ‖η‖) ^ (-M.s) ≤ M.K0 * M.fθ b η := by
  have h1 := (M.sup_bounds hb).1 η
  have hc := M.cLo_pos
  unfold K0
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have : M.C * ((1 + ‖η‖) ^ (-M.s) * M.cLo) ≤ M.C * M.fθ b η :=
    mul_le_mul_of_nonneg_left (by unfold cLo; linarith) M.C_nonneg
  linarith

lemma hasDerivAt_seg {p : P3Vec q × P3Vec r} {a : Fin q} {δ t : ℝ} (ξ : Fin d → ℝ)
    (ht : p + (t * δ) • eDir r a ∈ M.Θ') :
    HasDerivAt (fun τ => M.fθ (p + (τ * δ) • eDir r a) ξ) (δ * M.dθ (p + (t * δ) • eDir r a) a ξ) t := by
  have H := M.hdiff _ ht a ξ
  have hl : HasDerivAt (fun τ : ℝ => (τ - t) * δ) (1 * δ) t := ((hasDerivAt_id t).sub_const t).mul_const _
  rw [show (0 : ℝ) = (t - t) * δ by ring] at H
  have hc := (H.comp t hl).congr_deriv (by ring : _ = δ * M.dθ (p + (t * δ) • eDir r a) a ξ)
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  show _ = M.fθ (p + (t * δ) • eDir r a + ((τ - t) * δ) • eDir r a) ξ
  rw [add_assoc, ← add_smul, show t * δ + (τ - t) * δ = τ * δ by ring]

lemma euclidInv_le_wEnv (η : Fin d → ℝ) : (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ ≤ wEnv 1 η := by
  have := euclidW_le_wEnv (d := d) zero_le_one η
  rwa [rpow_neg_one] at this

/-- **One coordinate step**: value and `ω`-gradient of `f_{p+δe_a} - f_p` relative to `f_b`. -/
theorem step_bounds {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    {p : P3Vec q × P3Vec r} {a : Fin q} {δ : ℝ} (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ * δ) • eDir r a ∈ M.Θ')
    {b : P3Vec q × P3Vec r} (hb : b ∈ M.Θ') :
    (∀ η, |M.fθ (p + δ • eDir r a) η - M.fθ p η| ≤ (|δ| * (M.A * M.K0)) * wEnv (M.γ a) η * M.fθ b η) ∧
    (∀ η, ‖f' (p + δ • eDir r a) η - f' p η‖ ≤
      (|δ| * (Aω * M.K0)) * wEnv (M.γ a) η * wEnv 1 η * M.fθ b η) := by
  have h1 : p + ((1 : ℝ) * δ) • eDir r a = p + δ • eDir r a := by rw [one_mul]
  have h0 : p + ((0 : ℝ) * δ) • eDir r a = p := by rw [zero_mul, zero_smul, add_zero]
  have hA := M.hAB.A_nonneg
  have hK := M.K0_nonneg
  have hAω := hB2.Aω_nonneg
  have hfb : ∀ η, 0 ≤ M.fθ b η := M.f_nonneg hb
  have hγ := M.hAB.γ_nonneg a
  refine ⟨fun η => ?_, fun x => ?_⟩
  · have hseg' := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ => M.fθ (p + (τ * δ) • eDir r a) η)
      (f' := fun t => δ * M.dθ (p + (t * δ) • eDir r a) a η)
      (C := (|δ| * (M.A * M.K0)) * wEnv (M.γ a) η * M.fθ b η)
      (fun t ht => (M.hasDerivAt_seg η (hseg t ht)).hasDerivWithinAt) (fun t ht => ?_) 1 ⟨zero_le_one, le_rfl⟩
    · simp only [h1, h0, Real.norm_eq_abs, sub_zero, mul_one] at hseg'
      exact hseg'
    · have hP := hseg t (Ico_subset_Icc_self ht)
      rw [Real.norm_eq_abs, abs_mul]
      have hd1 := (M.hAB.d1 _ hP a η).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (euclidW_le_wEnv hγ η) hA) (M.f_nonneg hP η))
      have hfP := ((M.sup_bounds hP).2 η).trans (M.hi_le_K0 hb η)
      have hw := wEnv_nonneg (M.γ a) η
      calc |δ| * |M.dθ _ a η| ≤ |δ| * (M.A * wEnv (M.γ a) η * M.fθ (p + (t * δ) • eDir r a) η) :=
            mul_le_mul_of_nonneg_left hd1 (abs_nonneg δ)
        _ ≤ |δ| * (M.A * wEnv (M.γ a) η * (M.K0 * M.fθ b η)) := by gcongr
        _ = _ := by ring
  · -- the gradient, by `norm_fderiv_sub_le_of_param`
    set B : (Fin d → ℝ) → ℝ := fun y => |δ| * Aω * (1 + ‖(WithLp.toLp 2 y : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 y : E)‖)⁻¹ * (M.C * (1 + ‖y‖) ^ (-M.s)) with hBdef
    have hBc : Continuous B := by
      have hc1 : Continuous fun y : Fin d → ℝ => 1 + ‖(WithLp.toLp 2 y : E)‖ := by
        fun_prop
      have hp1 : ∀ y : Fin d → ℝ, 1 + ‖(WithLp.toLp 2 y : E)‖ ≠ 0 := fun y => by positivity
      have hp2 : ∀ y : Fin d → ℝ, 1 + ‖y‖ ≠ 0 := fun y => by positivity
      refine ((continuous_const.mul (hc1.rpow_const fun y => Or.inl (hp1 y))).mul
        (hc1.inv₀ hp1)).mul (continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
          fun y => Or.inl (hp2 y)))
    have hD : HasFDerivAt (fun y => M.fθ (p + ((1 : ℝ) * δ) • eDir r a) y - M.fθ (p + ((0 : ℝ) * δ) • eDir r a) y)
        (f' (p + δ • eDir r a) x - f' p x) x := by
      rw [h1, h0]
      exact (hB2.hf _ (h1 ▸ hseg 1 ⟨zero_le_one, le_rfl⟩) x).sub (hB2.hf _ (h0 ▸ hseg 0 ⟨le_rfl, zero_le_one⟩) x)
    have key := norm_fderiv_sub_le_of_param (G := fun τ y => M.fθ (p + (τ * δ) • eDir r a) y)
      (Gt := fun t y => δ * M.dθ (p + (t * δ) • eDir r a) a y)
      (Gt' := fun t y => δ • d' (p + (t * δ) • eDir r a) a y) (B := B)
      (fun t ht y => (M.hasDerivAt_seg y (hseg t ht)).hasDerivWithinAt)
      (fun t ht y => (hB2.hd _ (hseg t ht) a y).const_mul δ)
      (fun t ht y => by
        have hP := hseg t ht
        rw [norm_smul, Real.norm_eq_abs]
        have hd := hB2.hd' _ hP a y
        have hfP := (M.sup_bounds hP).2 y
        calc |δ| * ‖d' _ a y‖ ≤ |δ| * (Aω * (1 + ‖(WithLp.toLp 2 y : E)‖) ^ (-M.γ a) *
              (1 + ‖(WithLp.toLp 2 y : E)‖)⁻¹ * M.fθ (p + (t * δ) • eDir r a) y) :=
              mul_le_mul_of_nonneg_left hd (abs_nonneg δ)
          _ ≤ |δ| * (Aω * (1 + ‖(WithLp.toLp 2 y : E)‖) ^ (-M.γ a) *
              (1 + ‖(WithLp.toLp 2 y : E)‖)⁻¹ * (M.C * (1 + ‖y‖) ^ (-M.s))) := by gcongr
          _ = B y := by simp only [hBdef]; ring)
      hBc.continuousAt hD
    refine key.trans ?_
    simp only [hBdef]
    have e1 := euclidW_le_wEnv (d := d) hγ x
    have e2 := euclidInv_le_wEnv (d := d) x
    have e3 := M.hi_le_K0 hb x
    have := wEnv_nonneg (M.γ a) x; have := wEnv_nonneg 1 x
    have : 0 ≤ M.C * (1 + ‖x‖) ^ (-M.s) := mul_nonneg M.C_nonneg (by positivity)
    calc |δ| * Aω * (1 + ‖(WithLp.toLp 2 x : E)‖) ^ (-M.γ a) * (1 + ‖(WithLp.toLp 2 x : E)‖)⁻¹ *
          (M.C * (1 + ‖x‖) ^ (-M.s)) ≤ |δ| * Aω * wEnv (M.γ a) x * wEnv 1 x * (M.K0 * M.fθ b x) := by gcongr
      _ = _ := by ring


/-! ### The coordinate path inside the box -/

/-- The box `Θ = ∏_b [lo_b, hi_b]`. -/
def InBox (lo hi : Fin q → ℝ) (ϑ : P3Vec q) : Prop := ∀ b, lo b ≤ ϑ.ofLp b ∧ ϑ.ofLp b ≤ hi b

/-- `δ = Δₙu`. -/
noncomputable def dvec (n : ℕ) (u : P3Vec q) : Fin q → ℝ := fun b => M.Δ n b * u.ofLp b

/-- `(ϑ₀ + ∑_b l_bδ_be_b, η₀)`. -/
noncomputable def ptL (n : ℕ) (u : P3Vec q) (l : Fin q → ℝ) : P3Vec q × P3Vec r :=
  (M.ϑ0 + WithLp.toLp 2 (fun b => l b * M.dvec n u b), M.η0)

lemma ptL_mem {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ') (h0 : InBox lo hi M.ϑ0) {n : ℕ}
    {u : P3Vec q} (hu : InBox lo hi (M.pt n u M.η0).1) {l : Fin q → ℝ} (hl : ∀ b, 0 ≤ l b ∧ l b ≤ 1) :
    M.ptL n u l ∈ M.Θ' := by
  apply hΘ
  intro b
  have e : (M.ϑ0 + WithLp.toLp 2 (fun b => l b * M.dvec n u b)).ofLp b = M.ϑ0.ofLp b + l b * M.dvec n u b := rfl
  have e1 : (M.pt n u M.η0).1.ofLp b = M.ϑ0.ofLp b + M.dvec n u b := rfl
  obtain ⟨h0l, h0h⟩ := h0 b
  obtain ⟨hul, huh⟩ := hu b
  rw [e1] at hul huh
  obtain ⟨hl0, hl1⟩ := hl b
  show lo b ≤ (M.ϑ0 + WithLp.toLp 2 (fun b => l b * M.dvec n u b)).ofLp b ∧ _ ≤ hi b
  rw [e]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h0l), mul_nonneg hl0 (sub_nonneg.2 hul)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h0h), mul_nonneg hl0 (sub_nonneg.2 huh)]

/-- The `k`-th point of the coordinate path: the first `k` coordinates moved. -/
noncomputable def Pk (n : ℕ) (u : P3Vec q) (k : ℕ) : P3Vec q × P3Vec r :=
  M.ptL n u (fun b => if (b : ℕ) < k then 1 else 0)

lemma seg_eq (n : ℕ) (u : P3Vec q) (k : Fin q) (τ : ℝ) :
    M.Pk n u k + (τ * M.dvec n u k) • eDir r k =
      M.ptL n u (fun b => if (b : ℕ) < k then 1 else if b = k then τ else 0) := by
  unfold Pk ptL eDir
  refine Prod.ext ?_ (by simp)
  ext b
  simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases h1 : (b : ℕ) < k
  · have : b ≠ k := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    simp [h1, this]
  · by_cases h2 : b = k
    · subst h2; simp
    · simp [h1, h2]

lemma seg_one (n : ℕ) (u : P3Vec q) (k : Fin q) :
    M.Pk n u k + M.dvec n u k • eDir r k = M.Pk n u (k + 1) := by
  have := M.seg_eq n u k 1
  rw [one_mul] at this
  rw [this]
  unfold Pk
  congr 1
  funext b
  by_cases h1 : (b : ℕ) < k
  · simp [h1, show (b : ℕ) < k + 1 by omega]
  · by_cases h2 : b = k
    · subst h2; simp
    · have : ¬ (b : ℕ) < k + 1 := fun h => h2 (Fin.ext (by omega))
      simp [h1, h2, this]

lemma Pk_zero (n : ℕ) (u : P3Vec q) : M.Pk n u 0 = (M.ϑ0, M.η0) := by
  unfold Pk ptL; simp; rfl

lemma Pk_q (n : ℕ) (u : P3Vec q) : M.Pk n u q = M.pt n u M.η0 := by
  unfold Pk ptL pt dvec; simp

lemma seg_mem {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ') (h0 : InBox lo hi M.ϑ0) {n : ℕ}
    {u : P3Vec q} (hu : InBox lo hi (M.pt n u M.η0).1) (k : Fin q) :
    ∀ τ ∈ Icc (0 : ℝ) 1, M.Pk n u k + (τ * M.dvec n u k) • eDir r k ∈ M.Θ' := fun τ hτ => by
  rw [seg_eq]
  refine M.ptL_mem hΘ h0 hu fun b => ?_
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hτ
  · exact ⟨le_rfl, zero_le_one⟩

lemma Pk_mem {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ') (h0 : InBox lo hi M.ϑ0) {n : ℕ}
    {u : P3Vec q} (hu : InBox lo hi (M.pt n u M.η0).1) (k : ℕ) : M.Pk n u k ∈ M.Θ' :=
  M.ptL_mem hΘ h0 hu fun b => by split_ifs <;> simp

/-! ### Folding the path -/

lemma foldSum_sub_fθ {p p' : P3Vec q × P3Vec r} (hp : p ∈ M.Θ') (hp' : p' ∈ M.Θ') (n : ℕ) (ξ : Fin d → ℝ) :
    foldSum (M.h n) (M.fθ p') ξ - foldSum (M.h n) (M.fθ p) ξ =
      foldSum (M.h n) (fun y => M.fθ p' y - M.fθ p y) ξ := by
  unfold foldSum
  have hs : ∀ {p}, p ∈ M.Θ' → Summable fun k : Fin d → ℤ => M.fθ p (ξ + (2 * π / M.h n) • intVec k) :=
    fun hp => (summable_norm_foldV (F := ℝ) (M.hh n) M.hAB.s_gt
      (fun y => by rw [Real.norm_eq_abs]; exact M.abs_f_le hp y) ξ).of_norm
  rw [← (hs hp').tsum_sub (hs hp)]

/-- The folded path increments `(g_k)_h`, `g_k = f_{P_{k+1}} - f_{P_k}`. -/
noncomputable def gk (n : ℕ) (u : P3Vec q) (k : Fin q) : (Fin d → ℝ) → ℝ :=
  fun y => M.fθ (M.Pk n u (k + 1)) y - M.fθ (M.Pk n u k) y

/-- **`(f_θ)_h - (f_{θ₀})_h = ∑_k (g_k)_h`** for `θ = ϑ₀ + Δₙu` in the box. -/
lemma foldDiff_path {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ') (h0 : InBox lo hi M.ϑ0)
    {n : ℕ} {u : P3Vec q} (hu : InBox lo hi (M.pt n u M.η0).1) (ξ : Fin d → ℝ) :
    foldSum (M.h n) (M.fθ (M.pt n u M.η0)) ξ - foldSum (M.h n) (M.fθ (M.ϑ0, M.η0)) ξ =
      ∑ k : Fin q, foldSum (M.h n) (M.gk n u k) ξ := by
  have e : ∀ k : Fin q, foldSum (M.h n) (M.gk n u k) ξ =
      foldSum (M.h n) (M.fθ (M.Pk n u (k + 1))) ξ - foldSum (M.h n) (M.fθ (M.Pk n u k)) ξ := fun k =>
    (M.foldSum_sub_fθ (M.Pk_mem hΘ h0 hu k) (M.Pk_mem hΘ h0 hu (k + 1)) n ξ).symm
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun k => foldSum (M.h n) (M.fθ (M.Pk n u (k + 1))) ξ -
    foldSum (M.h n) (M.fθ (M.Pk n u k)) ξ) q, Finset.sum_range_sub (fun i => foldSum (M.h n) (M.fθ (M.Pk n u i)) ξ), M.Pk_q, M.Pk_zero]

/-- `K₁ = max(A, A_ω)K₀`. -/
noncomputable def K1 (Aω : ℝ) : ℝ := max M.A Aω * M.K0

/-- The symbol sum `S = ∑_k (g_k)_h/(f_{θ₀})_h`. -/
noncomputable def Ssym (n : ℕ) (u : P3Vec q) (ξ : Fin d → ℝ) : ℝ :=
  ∑ k : Fin q, foldSum (M.h n) (M.gk n u k) ξ / foldSum (M.h n) (M.fθ (M.ϑ0, M.η0)) ξ

/-- **The symbol `r_θ = (f_θ)_h/(f_{θ₀})_h - 1` on the box** (`lem:pc-K` hypotheses, via `lem:fold`(3) along the
coordinate path): `r_θ = S`, `|S| ≤ ∑_k|δ_k|K₁m_{γ_k}`, and on `{|ω|_∞ ≤ π/h} \ {0}` `S` is differentiable with
`‖∇S‖ ≤ ∑_k|δ_k|K₁(2+A_ω)w_{γ_k}w₁`. -/
theorem rsym_bounds {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ') (h0 : InBox lo hi M.ϑ0)
    {n : ℕ} {u : P3Vec q} (hu : InBox lo hi (M.pt n u M.η0).1) :
    (∀ ξ, foldSum (M.h n) (M.fθ (M.pt n u M.η0)) ξ / foldSum (M.h n) (M.fθ (M.ϑ0, M.η0)) ξ - 1 =
      M.Ssym n u ξ) ∧
    (∀ ξ, |M.Ssym n u ξ| ≤ ∑ k : Fin q, |M.dvec n u k| * M.K1 Aω * mEnv (M.h n) (M.γ k) ξ) ∧
    (∀ ξ : Fin d → ℝ, ‖ξ‖ ≤ π / M.h n → ξ ≠ 0 → ∃ D : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (M.Ssym n u) D ξ ∧
      ‖D‖ ≤ ∑ k : Fin q, |M.dvec n u k| * M.K1 Aω * (2 + Aω) * wEnv (M.γ k) ξ * wEnv 1 ξ) := by
  set b : P3Vec q × P3Vec r := (M.ϑ0, M.η0)
  have hb : b ∈ M.Θ' := M.mem0
  obtain ⟨hlo, hhi⟩ := M.sup_bounds hb
  have hpos : ∀ ξ, 0 < foldSum (M.h n) (M.fθ b) ξ := fun ξ =>
    foldSum_pos M.cLo_pos hlo hhi M.hAB.s_gt (M.hh n) ξ
  have hAω := hB2.Aω_nonneg
  have hK1 : 0 ≤ M.K1 Aω := mul_nonneg (le_max_of_le_left M.hAB.A_nonneg) M.K0_nonneg
  have hfb : ∀ η, 0 ≤ M.fθ b η := M.f_nonneg hb
  -- per-step bounds
  have hstep : ∀ k : Fin q, _ := fun k => by
    have hs := M.step_bounds hB2 (M.seg_mem hΘ h0 hu k) hb
    rw [M.seg_one] at hs
    obtain ⟨h1, h2⟩ := hs
    exact foldSym_bounds (f := M.fθ b) (g := M.gk n u k)
      (g' := fun η => f' (M.Pk n u (k + 1)) η - f' (M.Pk n u k) η) (h := M.h n)
      (A := |M.dvec n u k| * M.K1 Aω) (Af := Aω) (γ := M.γ k) M.cLo_pos hlo hhi M.hAB.s_gt
      (M.hAB.γ_nonneg k) (M.hh n) (mul_nonneg (abs_nonneg _) hK1) hAω (fun η _ => hB2.hf b hb η)
      (fun η _ => (hB2.hf' b hb η).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (euclidInv_le_wEnv η) hAω) (hfb η)))
      (fun η _ => (hB2.hf _ (M.Pk_mem hΘ h0 hu _) η).sub (hB2.hf _ (M.Pk_mem hΘ h0 hu _) η))
      (fun η => (h1 η).trans (by
        have := wEnv_nonneg (M.γ k) η; have := hfb η
        have : M.A * M.K0 ≤ M.K1 Aω := mul_le_mul_of_nonneg_right (le_max_left _ _) M.K0_nonneg
        gcongr))
      (fun η _ => (h2 η).trans (by
        have := wEnv_nonneg (M.γ k) η; have := wEnv_nonneg 1 η; have := hfb η
        have : Aω * M.K0 ≤ M.K1 Aω := mul_le_mul_of_nonneg_right (le_max_right _ _) M.K0_nonneg
        gcongr))
  refine ⟨fun ξ => ?_, fun ξ => ?_, fun ξ hξ hξ0 => ?_⟩
  · have e := M.foldDiff_path hΘ h0 hu ξ
    unfold Ssym
    rw [← Finset.sum_div, ← e, sub_div, div_self (hpos ξ).ne']
  · unfold Ssym
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (hstep k).1 ξ
  · have hd : ∀ k : Fin q, HasFDerivAt (fun y => foldSum (M.h n) (M.gk n u k) y / foldSum (M.h n) (M.fθ b) y)
        (fderiv ℝ (fun y => foldSum (M.h n) (M.gk n u k) y / foldSum (M.h n) (M.fθ b) y) ξ) ξ := fun k => by
      obtain ⟨D, hD, -⟩ := (hstep k).2 ξ hξ hξ0
      exact hD.differentiableAt.hasFDerivAt
    refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hd k, ?_⟩
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      obtain ⟨D, hD, hDb⟩ := (hstep k).2 ξ hξ hξ0
      rw [hD.fderiv]
      exact hDb.trans (le_of_eq (by ring))

end P3FoldModelAB

end MLEJets.Bridge
