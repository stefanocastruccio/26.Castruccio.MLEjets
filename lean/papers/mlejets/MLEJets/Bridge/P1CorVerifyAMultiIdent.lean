import MLEJets.Bridge.P1CorVerifyAMulti
import MLEJets.Bridge.P1CorVerifyMain

/-!
# `cor:verify`(a) with several boundary coordinates: `lem:gdkl` (`ass:ident`) and the complete corollary

Paper: main text, Corollary `cor:verify`(a) (`supp/part1.tex` l.243-262), Lemma `lem:gdkl` (`supp/part1.tex`
l.387-401; `arxiv/ms.tex` l.1882).

General (any `P1ScoreFamily`):
* `clm_apply_eq_sum`: `f v = ∑ₐ vₐ f(eₐ)` for a linear form on `ℝ^q`.
* `taylor1_dir`, `taylor2_dir`: first and second order expansion of `log f` along a direction `v` with
  `θ₀ + v ∈ U`, all of whose nonzero coordinates have the same order `g`
  (`|ℓ(θ₀+v) - ℓ(θ₀)| ≤ C_ℓw_g|v|₁`, `|ℓ(θ₀+v) - ℓ(θ₀) - ∂ℓ(θ₀)v| ≤ C_ℓw_g²|v|₁²`), from `ass:L`(ii) on the
  convex `U` and the mean value theorem.
* `symb_bounds_dir`: the directional version of `symb_bounds` (boundary order `g = d/2`).
* `quad_eq_hsS`: `vᵀIₙv = ½‖Πs_vΠ‖²_HS`, `s_v = ∑ₐvₐsₐ`, in the coordinates of any whitening.

Paper-specific (`P1ScoreFamily (q+1)`, coordinate `0` = `τ`, coordinates `j.succ` = boundary coordinates):
* **`klG_ge_multi`**: `lem:gdkl` with `lem:kl-main`(a): `KL ≥ c|u|² - C` on `Uₙ = Δₙ⁻¹(Θ - ϑ₀)`, from the
  per-direction two-sided bound `c|w|²log K ≤ wᵀ(Iₙ)_{θθ}w ≤ C|w|²log K` (`Iθ_sub_quad_two_sided`).
* `identAss_multi`, `P1ScoreLocal'.identAss_ret_multi`: `ass:ident` on the model, and on the `retΘ` extension.
* **`P1ScoreLocal'.cor_verify_a_multi_main1b_full`**: `cor:verify`(a) for `τ` and several boundary coordinates with
  the nuisance: `ass:info`, `ass:ident` and the maximum-likelihood clause of `thm:main1`(b), no named inputs.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Real Matrix GaussianLean Metric Set GaussianLean.Skeleton.LK
  GaussianLean.L2Compression GaussianLean.L2CosSin

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A linear form on `ℝ^q` in coordinates: `f v = ∑ₐ vₐ f(eₐ)`. -/
lemma clm_apply_eq_sum (f : (Fin q → ℝ) →L[ℝ] ℝ) (v : Fin q → ℝ) : f v = ∑ a, v a * f (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, smul_eq_mul]

section Dir

variable (P : P1ScoreFamily q N d)

/-- `|f(v)| ≤ B|v|₁` when `|f(eₐ)| ≤ B` on the coordinates where `v` is nonzero. -/
lemma abs_clm_le {f : (Fin q → ℝ) →L[ℝ] ℝ} {v : Fin q → ℝ} {B : ℝ}
    (hb : ∀ a, v a ≠ 0 → |f (Pi.single a 1)| ≤ B) : |f v| ≤ B * ∑ a, |v a| := by
  rw [clm_apply_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  by_cases h : v a = 0
  · simp [h]
  · rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hb a h) (abs_nonneg _)

/-- **First directional derivative bound** (`ass:L`(ii)): `|∂ℓ(θ)v| ≤ C_ℓw_g|v|₁` if every nonzero coordinate of `v`
has order `g`. -/
lemma Dℓ_dir_bound {g : ℝ} {v : Fin q → ℝ} (hv : ∀ a, v a ≠ 0 → P.γ a = g) {θ : Fin q → ℝ} (hθ : θ ∈ P.U)
    (ω : E) : |P.Dℓ θ P.η0 ω v| ≤ P.Cℓ * wN g ‖ω‖ * ∑ a, |v a| :=
  abs_clm_le fun a ha => by rw [← hv a ha]; exact P.b1 θ hθ P.η0 P.η0_mem a ω

/-- **Second directional derivative bound** (`ass:L`(ii)): `|∑ₐvₐ∂ₐ∂ℓ(θ)v| ≤ C_ℓw_g²|v|₁²`. -/
lemma D2ℓ_dir_bound {g : ℝ} {v : Fin q → ℝ} (hv : ∀ a, v a ≠ 0 → P.γ a = g) {θ : Fin q → ℝ} (hθ : θ ∈ P.U)
    (ω : E) : |∑ a, v a * P.D2ℓ a θ P.η0 ω v| ≤ P.Cℓ * wN g ‖ω‖ ^ 2 * (∑ a, |v a|) ^ 2 := by
  have hb : ∀ a, v a ≠ 0 → |P.D2ℓ a θ P.η0 ω v| ≤ (P.Cℓ * wN g ‖ω‖ ^ 2) * ∑ b, |v b| := by
    intro a ha
    refine abs_clm_le fun b hb => ?_
    have := P.b2 θ hθ P.η0 P.η0_mem a b ω
    rw [hv a ha, hv b hb] at this
    rw [sq]; linarith
  rw [sq (∑ a, |v a|), ← mul_assoc, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  by_cases h : v a = 0
  · simp [h]
  · rw [mul_comm _ |v a|]; exact mul_le_mul_of_nonneg_left (hb a h) (abs_nonneg _)

lemma seg_mem_dir {v : Fin q → ℝ} (hv : P.θ0 + v ∈ P.U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.θ0 + t • v ∈ P.U :=
  P.U_convex.add_smul_mem P.θ0_mem hv ht

lemma hasDerivAt_line_dir (v : Fin q → ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => P.θ0 + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add P.θ0

/-- **`ass:L`(ii) + mean value theorem, first order, along a direction**. -/
theorem taylor1_dir {g : ℝ} {v : Fin q → ℝ} (hv : ∀ a, v a ≠ 0 → P.γ a = g) (hU : P.θ0 + v ∈ P.U) (ω : E) :
    |P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * wN g ‖ω‖ * ∑ a, |v a| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => P.ℓ (P.θ0 + t • v) P.η0 ω) (P.Dℓ (P.θ0 + t • v) P.η0 ω v) t :=
    fun t => (P.d1 _ P.η0 ω).comp_hasDerivAt t (P.hasDerivAt_line_dir v t)
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => P.ℓ (P.θ0 + t • v) P.η0 ω) (C := P.Cℓ * wN g ‖ω‖ * ∑ a, |v a|)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact P.Dℓ_dir_bound hv (P.seg_mem_dir hU ht) ω)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [Real.norm_eq_abs] using h

/-- **`ass:L`(ii) + mean value theorem, second order, along a direction**:
`|ℓ(θ₀+v) - ℓ(θ₀) - ∂ℓ(θ₀)v| ≤ C_ℓw_g²|v|₁²`. -/
theorem taylor2_dir {g : ℝ} {v : Fin q → ℝ} (hv : ∀ a, v a ≠ 0 → P.γ a = g) (hU : P.θ0 + v ∈ P.U) (ω : E) :
    |P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω - P.Dℓ P.θ0 P.η0 ω v| ≤
      P.Cℓ * wN g ‖ω‖ ^ 2 * (∑ a, |v a|) ^ 2 := by
  set B : ℝ := P.Cℓ * wN g ‖ω‖ ^ 2 * (∑ a, |v a|) ^ 2 with hB
  have hd : ∀ t : ℝ, HasDerivAt (fun t => P.ℓ (P.θ0 + t • v) P.η0 ω) (P.Dℓ (P.θ0 + t • v) P.η0 ω v) t :=
    fun t => (P.d1 _ P.η0 ω).comp_hasDerivAt t (P.hasDerivAt_line_dir v t)
  have hψ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => P.Dℓ (P.θ0 + t • v) P.η0 ω v)
      (∑ a, v a * P.D2ℓ a (P.θ0 + t • v) P.η0 ω v) t := by
    intro t
    have e : (fun t : ℝ => P.Dℓ (P.θ0 + t • v) P.η0 ω v) =
        fun t : ℝ => ∑ a, v a * P.Dℓ (P.θ0 + t • v) P.η0 ω (Pi.single a 1) :=
      funext fun t => clm_apply_eq_sum _ v
    rw [e]
    exact HasDerivAt.fun_sum fun a _ =>
      ((P.d2 a _ P.η0 ω).comp_hasDerivAt t (P.hasDerivAt_line_dir v t)).const_mul (v a)
  have hψ' : ∀ t ∈ Icc (0 : ℝ) 1, |P.Dℓ (P.θ0 + t • v) P.η0 ω v - P.Dℓ P.θ0 P.η0 ω v| ≤ B := by
    intro t ht
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => P.Dℓ (P.θ0 + t • v) P.η0 ω v) (C := B)
      (fun t _ => (hψ t).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact P.D2ℓ_dir_bound hv (P.seg_mem_dir hU ht) ω)
      (left_mem_Icc.2 zero_le_one) ht
    simp only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero] at h
    have hB0 : 0 ≤ B := by
      have := P.Cℓ_nonneg; have : 0 ≤ wN g ‖ω‖ := by unfold wN; positivity
      positivity
    refine h.trans ?_
    rw [abs_of_nonneg ht.1]
    nlinarith [ht.2]
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => P.ℓ (P.θ0 + t • v) P.η0 ω - t * P.Dℓ P.θ0 P.η0 ω v) (C := B)
    (fun t _ => ((hd t).sub ((hasDerivAt_id t).mul_const _)).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hψ' t ht)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul, Real.norm_eq_abs] at h
  calc _ = |P.ℓ (P.θ0 + v) P.η0 ω - P.Dℓ P.θ0 P.η0 ω v - P.ℓ P.θ0 P.η0 ω| := by ring_nf
    _ ≤ B * 1 := h
    _ = B := mul_one B

/-- **The symbol `g_θ/g_{θ₀} - 1` along a boundary direction** (every nonzero coordinate of `v` of order `d/2`,
`|v|₁ ≤ T`): `|L| ≤ C_ℓT`, `|e^L - 1| ≤ C_ℓe^{C_ℓT}|v|₁(1+|ω|)^{-d/2}`,
`|e^L - 1 - ∂ℓ(θ₀)v| ≤ (C_ℓ²e^{C_ℓT} + C_ℓ)|v|₁²(1+|ω|)^{-d}` (`L = ℓ(θ₀+v) - ℓ(θ₀)`; `lem:gdkl`). -/
theorem symb_bounds_dir {v : Fin q → ℝ} (hv : ∀ a, v a ≠ 0 → P.γ a = (d : ℝ) / 2) (hU : P.θ0 + v ∈ P.U)
    {T : ℝ} (hvT : ∑ a, |v a| ≤ T) (ω : E) :
    |P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω| ≤ P.Cℓ * T ∧
    |Real.exp (P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1| ≤
      (P.Cℓ * Real.exp (P.Cℓ * T) * ∑ a, |v a|) * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) ∧
    |Real.exp (P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1 - P.Dℓ P.θ0 P.η0 ω v| ≤
      ((P.Cℓ ^ 2 * Real.exp (P.Cℓ * T) + P.Cℓ) * (∑ a, |v a|) ^ 2) * (1 + ‖ω‖) ^ (-(d : ℝ)) := by
  set L := P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω with hL
  set S := ∑ a, |v a| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  set w := (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hw2 : w ^ 2 = (1 + ‖ω‖) ^ (-(d : ℝ)) := rpow_half_sq _ (norm_nonneg ω)
  have hC := P.Cℓ_nonneg
  have h1 : |L| ≤ P.Cℓ * w * S := by
    have := P.taylor1_dir hv hU ω; rwa [wN_half_eq] at this
  have h2 : |L - P.Dℓ P.θ0 P.η0 ω v| ≤ P.Cℓ * w ^ 2 * S ^ 2 := by
    have := P.taylor2_dir hv hU ω; rwa [wN_half_eq] at this
  have hLT : |L| ≤ P.Cℓ * T := h1.trans (by
    calc P.Cℓ * w * S ≤ P.Cℓ * 1 * T := by gcongr
      _ = P.Cℓ * T := by ring)
  have hexp : Real.exp |L| ≤ Real.exp (P.Cℓ * T) := Real.exp_le_exp.2 hLT
  refine ⟨hLT, ?_, ?_⟩
  · refine (abs_exp_sub_one_le L).trans ?_
    calc |L| * Real.exp |L| ≤ (P.Cℓ * w * S) * Real.exp (P.Cℓ * T) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  · have e : Real.exp L - 1 - P.Dℓ P.θ0 P.η0 ω v = (Real.exp L - 1 - L) + (L - P.Dℓ P.θ0 P.η0 ω v) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : |Real.exp L - 1 - L| ≤ P.Cℓ ^ 2 * Real.exp (P.Cℓ * T) * w ^ 2 * S ^ 2 := by
      refine (exp_sub_one_sub_le L).trans ?_
      have hL2 : L ^ 2 ≤ (P.Cℓ * w * S) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc L ^ 2 * Real.exp |L| ≤ (P.Cℓ * w * S) ^ 2 * Real.exp (P.Cℓ * T) :=
            mul_le_mul hL2 hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    rw [← hw2]
    nlinarith [h2, h3]

/-- **`vᵀIₙv = ½‖Πs_vΠ‖²_HS`**, `s_v = ∑ₐvₐsₐ`, in the coordinates of any whitening of `Σₙ(0,η₀)`
(`quad_info_eq_hs`). -/
lemma quad_eq_hsS (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (Δ : ℕ → Fin q → ℝ) (Wh : (P.cov K x Δ).Whitening) (n : ℕ) (v : Fin q → ℝ) :
    v ⬝ᵥ (P.Iθ K x hx n *ᵥ v) = (1 / 2) * hsS (P1CovData.l2MatF Wh n (fun ω => ∑ a, v a * P.sc a ω)) := by
  set C := P.cov K x one
  let Wh' : C.Whitening :=
    { W := Wh.W, unit := Wh.unit, eq := fun n => by
        have h1 : Wh.W n * (Wh.W n)ᵀ = specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) := Wh.eq_f0 n
        have h2 : C.Sig n 0 C.η0 = specCov volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
          rw [P1CovData.Sig, C.F_zero n]; rfl
        exact h1.trans h2.symm }
  have hdri : ∀ n η a, Integrable fun ω => P.DrE one n 0 η ω (Pi.single a 1) * C.f0 ω :=
    P1CovData.integrable_dSig_of_dom (C := C) (P.DrE one) (fun n η a => P.hdr one n a 0 η)
      (P.hdom K x one)
  have h := C.quad_info_eq_hs hx (fun _ _ _ _ => Real.exp_pos _) (fun n η a => P.hdr one n a 0 η) hdri Wh' n v
  have hsv : ∀ ω, P1CovData.sv (P.DrE one) n C.η0 v ω = ∑ a, v a * P.sc a ω := fun ω => by
    rw [P1CovData.sv_eq_sum]
    change ∑ a, v a * P.DrE one n 0 P.η0 ω (Pi.single a 1) = _
    simp only [P.DrE_one_truth]
  simp only [hsv] at h
  exact h

end Dir

/-- The boundary part of a parameter: `v₀ = 0`, `v_{j+1} = ϑ_{j+1} - θ₀_{j+1}`, so `(τ₀, θ) = θ₀ + v`. -/
def bdir (θ0 ϑ : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ := Function.update (ϑ - θ0) 0 0

@[simp] lemma bdir_zero (θ0 ϑ : Fin (q + 1) → ℝ) : bdir θ0 ϑ 0 = 0 := by simp [bdir]

@[simp] lemma bdir_succ (θ0 ϑ : Fin (q + 1) → ℝ) (j : Fin q) : bdir θ0 ϑ j.succ = ϑ j.succ - θ0 j.succ := by
  simp [bdir, Fin.succ_ne_zero]

/-- A quadratic form on a vector with vanishing `0`-coordinate is the form of the `succ` block. -/
lemma quad_succ_block (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) {v : Fin (q + 1) → ℝ} (h0 : v 0 = 0) :
    v ⬝ᵥ (M *ᵥ v) = (fun j => v j.succ) ⬝ᵥ (M.submatrix Fin.succ Fin.succ *ᵥ fun j => v j.succ) := by
  simp [dotProduct, mulVec, Fin.sum_univ_succ, h0]

/-- `‖u‖² ≤ ∑ₐ uₐ²` for the sup norm. -/
lemma pi_norm_sq_le_sum {p : ℕ} (u : Fin p → ℝ) : ‖u‖ ^ 2 ≤ ∑ a, u a ^ 2 := by
  have hle : ‖u‖ ≤ √(∑ a, u a ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun a => u a ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ a))
  have := pow_le_pow_left₀ (norm_nonneg u) hle 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at this

lemma quad_single {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    (Pi.single j (1 : ℝ) : Fin p → ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M j j := by
  simp [dotProduct, mulVec, Pi.single_apply]

lemma sum_sq_single {p : ℕ} (j : Fin p) : ∑ i, (Pi.single j (1 : ℝ) : Fin p → ℝ) i ^ 2 = 1 := by
  simp [Pi.single_apply]

set_option maxHeartbeats 4000000 in
/-- **`lem:gdkl` with `lem:kl-main`(a), `τ` and several boundary coordinates** (the paper's `f_ϑ = e^τg_θ`): on
designs of `Kₙ ≥ 1` distinct points in a bounded `D`, if `s_τ ≡ 1`, every other coordinate has order `d/2`,
eventually `c|w|²log Kₙ ≤ wᵀ(Iₙ)_{θθ}w ≤ C|w|²log Kₙ` for all `w` (`Iθ_sub_quad_two_sided`), `Kₙ ≥ 2` eventually,
and on `Θ`: `ℓ(ϑ) = (τ - τ₀) + ℓ(τ₀, θ)`, `(τ₀,θ) ∈ U`, `|ϑ - ϑ₀|_∞ ≤ T`, then the Gaussian divergence
`KL(P_{ϑ,η₀} ‖ P₀)` satisfies `KL ≥ c|u|² - C` for all `u ∈ Uₙ = Δₙ⁻¹(Θ - ϑ₀)`, eventually.
Proof as `klG_ge_boundary`, along the direction `v = (0, θ - θ₀)`: `g_θ = s_v + R_θ`, `|R_θ| ≤ C|v|₁²(1+|ω|)^{-d}`
(`symb_bounds_dir`), `‖Πs_vΠ‖²_HS = 2vᵀIₙv` (`quad_eq_hsS`), so `tr{(Πg_θΠ)²} ≥ vᵀIₙv - C ≥ c|θ-θ₀|²log K - C`. -/
theorem klG_ge_multi (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK1 : ∀ n, 1 ≤ K n)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    {clo Cup : ℝ} (hclo : 0 < clo)
    (hquad : ∀ᶠ n in atTop, ∀ w : Fin q → ℝ,
      clo * (∑ i, w i ^ 2) * Real.log (K n) ≤ w ⬝ᵥ ((P.Iθ K x hx n).submatrix Fin.succ Fin.succ *ᵥ w) ∧
      w ⬝ᵥ ((P.Iθ K x hx n).submatrix Fin.succ Fin.succ *ᵥ w) ≤ Cup * (∑ i, w i ^ 2) * Real.log (K n))
    (hK2 : ∀ᶠ n in atTop, 2 ≤ K n)
    {Θ : Set (Fin (q + 1) → ℝ)} {T : ℝ} (hT0 : 0 ≤ T)
    (hΘU : ∀ ϑ ∈ Θ, P.θ0 + bdir P.θ0 ϑ ∈ P.U)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω = (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + bdir P.θ0 ϑ) P.η0 ω)
    (hT : ∀ ϑ ∈ Θ, ∀ a, |ϑ a - P.θ0 a| ≤ T) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c * ‖u‖ ^ 2 - C ≤ P.klG K x hx n u := by
  set Δ := P.Δn K x hx with hΔ
  set Pc := P.cov K x Δ with hPc
  set Wh := Pc.sqrtWhitening hx with hWh
  have hCℓ := P.Cℓ_nonneg
  have heven : ∀ ω, Pc.f0 (-ω) = Pc.f0 ω := fun ω => by
    show Real.exp _ = Real.exp _; rw [P.even]
  have hratio : ∀ ω ζ, Pc.f0 ω ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ P.s * Pc.f0 (ω - ζ) := P.f0_ratio
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_pos.le P.c0_pos.le
  obtain ⟨C₁, hC₁, hHS⟩ := P1CovData.hsS_l2MatF_le_w (C := Pc) hd hD hCF heven hratio
  obtain ⟨C₂, hC₂, hTR⟩ := P1CovData.abs_trace_l2MatF_le (C := Pc) hd hD hCF heven hratio
  -- constants
  set T1 : ℝ := (q + 1) * T with hT1
  have hT10 : 0 ≤ T1 := by positivity
  set Lm : ℝ := T + P.Cℓ * T1 with hLm
  set bK : ℝ := Real.exp Lm with hbK
  set KLc : ℝ := 1 / (2 * (√bK + 1) ^ 2) with hKLc
  have hKLc0 : 0 < KLc := by positivity
  set BR : ℝ := P.Cℓ ^ 2 * Real.exp (P.Cℓ * T1) + P.Cℓ with hBR
  set BG : ℝ := P.Cℓ * Real.exp (P.Cℓ * T1) with hBG
  set Cm : ℝ := Real.exp T * C₂ * BG with hCm
  set a : ℝ := Real.exp (-(2 * T)) * clo with ha
  have ha0 : 0 < a := by positivity
  set Cc : ℝ := Real.exp (2 * T) * (C₁ * BR ^ 2 * T1 ^ 4) + 2 * Cm ^ 2 * T1 ^ 2 with hCc
  set Cu : ℝ := max Cup 1 with hCu
  have hCu1 : 1 ≤ Cu := le_max_right _ _
  set mm : ℝ := min (Real.exp (-(2 * T))) (a / Cu) with hmm
  have hmm0 : 0 < mm := lt_min (Real.exp_pos _) (div_pos ha0 (by linarith))
  refine ⟨KLc * mm, KLc * Cc, mul_pos hKLc0 hmm0, ?_⟩
  filter_upwards [hquad, hK2] with n hqn hK2n
  intro u hu'
  set ϑ := p3Loc P.θ0 (Δ n) u with hϑdef
  have hϑ : ϑ ∈ Θ := hu'
  set t := ϑ 0 - P.θ0 0 with ht
  set v := bdir P.θ0 ϑ with hvdef
  set w : Fin q → ℝ := fun j => v j.succ with hwdef
  set S := ∑ a, |v a| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  have htT : |t| ≤ T := hT ϑ hϑ 0
  have hvT : ∀ a, |v a| ≤ T := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [hvdef, hT0]
    · simp only [hvdef, bdir_succ]; exact hT ϑ hϑ j.succ
  have hST : S ≤ T1 := by
    calc S ≤ ∑ _a : Fin (q + 1), T := Finset.sum_le_sum fun a _ => hvT a
      _ = T1 := by simp [hT1]
  have hv : ∀ a, v a ≠ 0 → P.γ a = (d : ℝ) / 2 := fun a ha => by
    revert ha
    refine Fin.cases ?_ (fun j => ?_) a
    · intro h; exact absurd (bdir_zero P.θ0 ϑ) h
    · intro _; exact hγ j
  have hϑ1 : P.θ0 + v ∈ P.U := hΘU ϑ hϑ
  have hsb := fun ω => P.symb_bounds_dir hv hϑ1 hST ω
  -- the symbols
  set sv : E → ℝ := fun ω => ∑ a, v a * P.sc a ω with hsvdef
  have hsv_eq : ∀ ω, P.Dℓ P.θ0 P.η0 ω v = sv ω := fun ω => clm_apply_eq_sum _ v
  set L : E → ℝ := fun ω => P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω with hLdef
  set G : E → ℝ := fun ω => Real.exp (L ω) - 1 with hGdef
  set Rf : E → ℝ := fun ω => G ω - sv ω with hRdef
  set rf : E → ℝ := fun ω => Real.exp (P.ℓ ϑ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 with hrdef
  have hLm' : Measurable L := (P.meas _ _).sub (P.meas _ _)
  have hGm : Measurable G := (Real.measurable_exp.comp hLm').sub_const 1
  have hsm : Measurable sv := Finset.measurable_sum _ fun a _ => (P.sc_meas a).const_mul _
  have hRm : Measurable Rf := hGm.sub hsm
  have hpow1 : ∀ (ω : E) (γ : ℝ), 0 ≤ γ → (1 + ‖ω‖) ^ (-γ) ≤ 1 := fun ω γ hγ =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hd1 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hGb : ∀ ω, |G ω| ≤ (BG * S) * (1 + ‖ω‖) ^ (-((d : ℝ) / 2)) := fun ω => by
    have := (hsb ω).2.1; simpa only [hBG] using this
  have hRb : ∀ ω, |Rf ω| ≤ (BR * S ^ 2) * (1 + ‖ω‖) ^ (-(d : ℝ)) := fun ω => by
    have := (hsb ω).2.2; rw [hsv_eq] at this; exact this
  have hGB : ∀ ω, |G ω| ≤ BG * S := fun ω =>
    (hGb ω).trans (mul_le_of_le_one_right (by positivity) (hpow1 ω _ hd2))
  have hRB : ∀ ω, |Rf ω| ≤ BR * S ^ 2 := fun ω =>
    (hRb ω).trans (mul_le_of_le_one_right (by positivity) (hpow1 ω _ hd1))
  have hsB : ∀ ω, |sv ω| ≤ P.Cℓ * S := fun ω => by
    rw [← hsv_eq]
    refine (P.Dℓ_dir_bound hv P.θ0_mem ω).trans ?_
    have := wN_le_one hd2 ‖ω‖
    calc P.Cℓ * wN ((d : ℝ) / 2) ‖ω‖ * S ≤ P.Cℓ * 1 * S := by gcongr
      _ = P.Cℓ * S := by ring
  -- `r = c_τ + e^t g`
  have hr_eq : ∀ ω, rf ω = (Real.exp t - 1) + Real.exp t * G ω := fun ω => by
    have h1 : P.ℓ ϑ P.η0 ω = t + P.ℓ (P.θ0 + v) P.η0 ω := hscale ϑ hϑ ω
    show Real.exp (P.ℓ ϑ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1 = (Real.exp t - 1) +
      Real.exp t * (Real.exp (P.ℓ (P.θ0 + v) P.η0 ω - P.ℓ P.θ0 P.η0 ω) - 1)
    rw [h1, Real.exp_add, Real.exp_sub (P.ℓ (P.θ0 + v) P.η0 ω)]
    ring
  have hMr : P1CovData.l2MatF Wh n rf = (Real.exp t - 1) • (1 : Matrix _ _ ℝ) +
      Real.exp t • P1CovData.l2MatF Wh n G := by
    have e1' : P1CovData.l2MatF Wh n rf =
        P1CovData.l2MatF Wh n (fun ω => (Real.exp t - 1) + Real.exp t * G ω) := by
      congr 1; funext ω; exact hr_eq ω
    rw [e1', P1CovData.l2MatF_add Wh n (g := fun _ => Real.exp t - 1) (h := fun ω => Real.exp t * G ω)
      measurable_const (B := |Real.exp t - 1|) (fun _ => le_rfl) (hGm.const_mul _)
      (B' := Real.exp t * (BG * S)) (fun ω => by
        rw [abs_mul, abs_of_pos (Real.exp_pos t)]
        exact mul_le_mul_of_nonneg_left (hGB ω) (Real.exp_pos t).le),
      P1CovData.l2MatF_const, P1CovData.l2MatF_const_mul]
  have hMG : P1CovData.l2MatF Wh n G = P1CovData.l2MatF Wh n sv + P1CovData.l2MatF Wh n Rf := by
    have e1' : P1CovData.l2MatF Wh n G = P1CovData.l2MatF Wh n (fun ω => sv ω + Rf ω) := by
      congr 1; funext ω; simp only [hRdef]; ring
    rw [e1', P1CovData.l2MatF_add Wh n hsm hsB hRm hRB]
  -- Hilbert–Schmidt bounds
  have hK1n := hK1 n
  have hKr1 : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1n
  have hKr0 : (0 : ℝ) ≤ (K n : ℝ) := by linarith
  have hLg0 : 0 ≤ Real.log (K n) := Real.log_nonneg hKr1
  have hLgp : 0 < Real.log (K n) := Real.log_pos (by exact_mod_cast hK2n)
  set Q := v ⬝ᵥ (P.Iθ K x hx n *ᵥ v) with hQ
  have hSs : hsS (P1CovData.l2MatF Wh n sv) = 2 * Q := by
    have h := P.quad_eq_hsS K x hx Δ Wh n v
    rw [← hQ] at h
    linarith
  have hQw : Q = w ⬝ᵥ ((P.Iθ K x hx n).submatrix Fin.succ Fin.succ *ᵥ w) :=
    quad_succ_block _ (bdir_zero P.θ0 ϑ)
  set Sw := ∑ i, w i ^ 2 with hSw
  have hSw0 : 0 ≤ Sw := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQlo : clo * Sw * Real.log (K n) ≤ Q := by rw [hQw]; exact (hqn w).1
  have hHR : hsS (P1CovData.l2MatF Wh n Rf) ≤ C₁ * (BR * S ^ 2) ^ 2 :=
    hHS Wh n (hxD n) (hx n) hK1n Rf (BR * S ^ 2) hRm (by positivity) hRb
  have hTRn : |(P1CovData.l2MatF Wh n G).trace| ≤ C₂ * (BG * S) * √(K n : ℝ) :=
    hTR Wh n (hxD n) (hx n) hK1n G (BG * S) hGm (by positivity) hGb
  have hGlow : Q - C₁ * (BR * S ^ 2) ^ 2 ≤ hsS (P1CovData.l2MatF Wh n G) := by
    have h := hsS_add_ge (P1CovData.l2MatF Wh n sv) (P1CovData.l2MatF Wh n Rf)
    rw [← hMG, hSs] at h
    linarith
  have hKeq : ((Pc.K n : ℕ) : ℝ) = (K n : ℝ) := rfl
  have hX : hsS (P1CovData.l2MatF Wh n rf) = (Real.exp t - 1) ^ 2 * (K n : ℝ) +
      2 * (Real.exp t - 1) * (Real.exp t * (P1CovData.l2MatF Wh n G).trace) +
      Real.exp t ^ 2 * hsS (P1CovData.l2MatF Wh n G) := by
    rw [hMr, hsS_const_add, Matrix.trace_smul, hsS_smul, smul_eq_mul, hKeq]
  -- scalar bounds
  have hS4 : (BR * S ^ 2) ^ 2 ≤ BR ^ 2 * T1 ^ 4 := by
    have h2 : S ^ 2 ≤ T1 ^ 2 := pow_le_pow_left₀ hS0 hST 2
    have : (S ^ 2) ^ 2 ≤ (T1 ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    calc (BR * S ^ 2) ^ 2 = BR ^ 2 * (S ^ 2) ^ 2 := by ring
      _ ≤ BR ^ 2 * (T1 ^ 2) ^ 2 := by gcongr
      _ = BR ^ 2 * T1 ^ 4 := by ring
  have htT' := abs_le.1 htT
  have hE2lo : Real.exp (-(2 * T)) ≤ Real.exp t ^ 2 := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hE2hi : Real.exp t ^ 2 ≤ Real.exp (2 * T) := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hEhi : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  -- third term
  have hA0 : 0 ≤ clo * Sw * Real.log (K n) := by positivity
  have hB0 : 0 ≤ C₁ * (BR * S ^ 2) ^ 2 := by positivity
  have hT3 : Real.exp (-(2 * T)) * (clo * Sw * Real.log (K n)) - Real.exp (2 * T) * (C₁ * BR ^ 2 * T1 ^ 4) ≤
      Real.exp t ^ 2 * hsS (P1CovData.l2MatF Wh n G) := by
    have h1 : Real.exp t ^ 2 * (Q - C₁ * (BR * S ^ 2) ^ 2) ≤
        Real.exp t ^ 2 * hsS (P1CovData.l2MatF Wh n G) :=
      mul_le_mul_of_nonneg_left hGlow (sq_nonneg _)
    have h2 : Real.exp (-(2 * T)) * (clo * Sw * Real.log (K n)) ≤ Real.exp t ^ 2 * Q :=
      mul_le_mul hE2lo hQlo hA0 (sq_nonneg _)
    have h3 : Real.exp t ^ 2 * (C₁ * (BR * S ^ 2) ^ 2) ≤ Real.exp (2 * T) * (C₁ * BR ^ 2 * T1 ^ 4) :=
      mul_le_mul hE2hi (by have := mul_le_mul_of_nonneg_left hS4 hC₁; linarith) hB0 (Real.exp_pos _).le
    nlinarith
  -- second term
  have hT2 : -((1 / 2) * (K n : ℝ) * (Real.exp t - 1) ^ 2 + 2 * Cm ^ 2 * S ^ 2) ≤
      2 * (Real.exp t - 1) * (Real.exp t * (P1CovData.l2MatF Wh n G).trace) := by
    refine cross_ge hKr0 ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos t), abs_of_nonneg hS0]
    calc Real.exp t * |(P1CovData.l2MatF Wh n G).trace| ≤ Real.exp T * (C₂ * (BG * S) * √(K n : ℝ)) :=
          mul_le_mul hEhi hTRn (abs_nonneg _) (Real.exp_pos _).le
      _ = Cm * S * √(K n : ℝ) := by simp only [hCm]; ring
  -- first term
  have hc2 : Real.exp (-(2 * T)) * t ^ 2 ≤ (Real.exp t - 1) ^ 2 := by
    have h := abs_exp_sub_one_ge t
    have h' : Real.exp (-T) * |t| ≤ |Real.exp t - 1| :=
      le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (abs_nonneg t)) h
    have := pow_le_pow_left₀ (by positivity) h' 2
    rw [mul_pow, sq_abs, sq_abs, ← Real.exp_natCast_mul] at this
    convert this using 2; push_cast; ring_nf
  -- the norm of `u`
  have hI00 : P.Iθ K x hx n 0 0 = K n / 2 := P.Iθ_self_of_unit K x hx n hu
  have hcoord : ∀ a : Fin (q + 1), 0 < P.Iθ K x hx n a a →
      u a ^ 2 = (ϑ a - P.θ0 a) ^ 2 * P.Iθ K x hx n a a := by
    intro a ha
    have hϑa : ϑ a - P.θ0 a = 1 / √(P.Iθ K x hx n a a) * u a := by
      simp only [hϑdef, p3Loc, Pi.add_apply, hΔ, Δn]; ring
    have hsq := Real.sq_sqrt ha.le
    have hsp := Real.sqrt_pos.2 ha
    rw [hϑa, mul_pow, div_pow, one_pow, hsq]
    field_simp
  have hdiag : ∀ j : Fin q, clo * Real.log (K n) ≤ P.Iθ K x hx n j.succ j.succ ∧
      P.Iθ K x hx n j.succ j.succ ≤ Cup * Real.log (K n) := fun j => by
    have h := hqn (Pi.single j 1)
    rw [quad_single, sum_sq_single, mul_one, mul_one] at h
    exact h
  have hu0 : u 0 ^ 2 = t ^ 2 * (K n / 2) := by
    rw [hcoord 0 (by rw [hI00]; positivity), hI00]
  have husucc : ∀ j : Fin q, u j.succ ^ 2 ≤ w j ^ 2 * (Cu * Real.log (K n)) := fun j => by
    have hpos : 0 < P.Iθ K x hx n j.succ j.succ := lt_of_lt_of_le (mul_pos hclo hLgp) (hdiag j).1
    rw [hcoord j.succ hpos]
    have hwj : w j = ϑ j.succ - P.θ0 j.succ := by simp [hwdef, hvdef]
    rw [hwj]
    refine mul_le_mul_of_nonneg_left ((hdiag j).2.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hLg0
  have hnorm : ‖u‖ ^ 2 ≤ t ^ 2 * (K n / 2) + Cu * Real.log (K n) * Sw := by
    refine (pi_norm_sq_le_sum u).trans ?_
    rw [Fin.sum_univ_succ, hu0, hSw, Finset.mul_sum]
    gcongr with j
    calc u j.succ ^ 2 ≤ w j ^ 2 * (Cu * Real.log (K n)) := husucc j
      _ = Cu * Real.log (K n) * w j ^ 2 := by ring
  -- assembly: `tr(E²) ≥ mm|u|² - Cc`
  have hXlow : mm * ‖u‖ ^ 2 - Cc ≤ hsS (P1CovData.l2MatF Wh n rf) := by
    have hm1 : mm * (t ^ 2 * (K n / 2)) ≤ (1 / 2) * (K n : ℝ) * (Real.exp t - 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_left (Real.exp (-(2 * T))) (a / Cu))
        (show 0 ≤ t ^ 2 * (K n / 2) by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (K n : ℝ) / 2 by positivity)]
    have hm2 : mm * (Cu * Real.log (K n) * Sw) ≤ a * Sw * Real.log (K n) := by
      have h1 : mm * (Cu * Real.log (K n) * Sw) ≤ a / Cu * (Cu * Real.log (K n) * Sw) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h2 : a / Cu * (Cu * Real.log (K n) * Sw) = a * Sw * Real.log (K n) := by
        field_simp
      linarith
    have hnu : mm * ‖u‖ ^ 2 ≤ mm * (t ^ 2 * (K n / 2)) + mm * (Cu * Real.log (K n) * Sw) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hnorm hmm0.le
    have hCm2 : 2 * Cm ^ 2 * S ^ 2 ≤ 2 * Cm ^ 2 * T1 ^ 2 := by
      have : S ^ 2 ≤ T1 ^ 2 := pow_le_pow_left₀ hS0 hST 2
      gcongr
    have ha' : a * Sw * Real.log (K n) = Real.exp (-(2 * T)) * (clo * Sw * Real.log (K n)) := by
      simp only [ha]; ring
    rw [hX]
    simp only [hCc]
    linarith
  -- the divergence
  have hpos : ∀ n u η ω, 0 < Pc.F n u η ω := fun _ _ _ _ => Real.exp_pos _
  have hrng : ∀ ω, Real.exp (-Lm) ≤ 1 + rf ω ∧ 1 + rf ω ≤ bK := by
    intro ω
    have e : 1 + rf ω = Real.exp (t + L ω) := by
      rw [hr_eq ω]; simp only [hGdef]; rw [Real.exp_add]; ring
    have hL1 : |L ω| ≤ P.Cℓ * T1 :=
      (hsb ω).1.trans (mul_le_mul_of_nonneg_left le_rfl hCℓ)
    have hb : |t + L ω| ≤ Lm := (abs_add_le _ _).trans (add_le_add htT hL1)
    rw [e]
    exact ⟨Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).1]),
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hb).2])⟩
  have hrm : Measurable rf :=
    ((Real.measurable_exp.comp (P.meas _ _)).div (Real.measurable_exp.comp (P.meas _ _))).sub_const 1
  have hrB : ∀ ω, |rf ω| ≤ bK + 1 := fun ω => by
    obtain ⟨h1, h2⟩ := hrng ω
    have : 0 < Real.exp (-Lm) := Real.exp_pos _
    rw [abs_le]; constructor <;> linarith
  have heig := fun i => eigen_l2Mat_of_range (P1CovData.ortho_basis Wh n) (P1CovData.bddSymb_fst hrm hrB)
    (c := Real.exp (-Lm)) (C := bK) (Eventually.of_forall fun p => hrng p.1) i
  obtain ⟨-, h1, -⟩ := kl_both_bounds_of_l2 (Pc.toCovData hx hpos (P.DrE Δ))
    (R := Pc.l2Rep Wh (P.DrE Δ) (P.D2rE Δ) 0) (Pc.l2Rep_whitens (Wh := Wh) (P.DrE Δ) (P.D2rE Δ) 0) rfl n u
    (Real.exp_pos _) heig
  have hTX : ((Pc.l2Rep Wh (P.DrE Δ) (P.D2rE Δ) 0).Eη n u Pc.η0 *
      (Pc.l2Rep Wh (P.DrE Δ) (P.D2rE Δ) 0).Eη n u Pc.η0).trace = hsS (P1CovData.l2MatF Wh n rf) :=
    hsS_eq_trace (l2Mat_transpose _ _)
  have hKL : hsS (P1CovData.l2MatF Wh n rf) / (2 * (√bK + 1) ^ 2) ≤ P.klG K x hx n u := by
    rw [← hTX]
    exact h1
  have e : hsS (P1CovData.l2MatF Wh n rf) / (2 * (√bK + 1) ^ 2) = KLc * hsS (P1CovData.l2MatF Wh n rf) := by
    simp only [hKLc]; ring
  rw [e] at hKL
  have := mul_le_mul_of_nonneg_left hXlow hKLc0.le
  nlinarith

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Real Matrix GaussianLean Metric Set GaussianLean.Skeleton.LK

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:ident` for `cor:verify`(a), `τ` and several boundary coordinates**, on the Part 1 model of the family with
the Gaussian divergence `kl₁ = KL(P_{ϑ,η₀} ‖ P₀)`: `klG_ge_multi` with `Kₙ → ∞`; `H ⊆ H'` compact convex with
`η₀ ∈ H` and nonempty intrinsic interior. -/
theorem identAss_multi (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK1 : ∀ n, 1 ≤ K n)
    (hKt : Tendsto (fun n => (K n : ℝ)) atTop atTop)
    (hu : ∀ ω, P.sc 0 ω = 1) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    {clo Cup : ℝ} (hclo : 0 < clo)
    (hquad : ∀ᶠ n in atTop, ∀ w : Fin q → ℝ,
      clo * (∑ i, w i ^ 2) * Real.log (K n) ≤ w ⬝ᵥ ((P.Iθ K x hx n).submatrix Fin.succ Fin.succ *ᵥ w) ∧
      w ⬝ᵥ ((P.Iθ K x hx n).submatrix Fin.succ Fin.succ *ᵥ w) ≤ Cup * (∑ i, w i ^ 2) * Real.log (K n))
    {Θ : Set (Fin (q + 1) → ℝ)} {T : ℝ} (hT0 : 0 ≤ T)
    (hΘU : ∀ ϑ ∈ Θ, P.θ0 + bdir P.θ0 ϑ ∈ P.U)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω = (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + bdir P.θ0 ϑ) P.η0 ω)
    (hT : ∀ ϑ ∈ Θ, ∀ a, |ϑ a - P.θ0 a| ≤ T)
    (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) (q + 1) N)
    (trE2 kl₂ : ℕ → (Fin (q + 1) → ℝ) → ℝ) {H : Set N} (hH : H ⊆ P.H') (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) :
    IdentAss (P.model K x hx Θ Dset O trE2 (P.klG K x hx) kl₂) H := by
  have hK2 : ∀ᶠ n in atTop, 2 ≤ K n := by
    filter_upwards [hKt.eventually_ge_atTop 2] with n hn
    exact_mod_cast hn
  obtain ⟨c, C, hc, hev⟩ := P.klG_ge_multi hd K x hx hD hxD hK1 hu hγ hclo hquad hK2 hT0 hΘU hscale hT
  exact ⟨hH, hHc, hHv, hη₀, hint, c, C, hc, hev⟩

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Real Matrix GaussianLean Metric Set GaussianLean.Skeleton.LK

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A compact set has bounded coordinate deviations from `ϑ₀`. -/
lemma coord_bound_of_compact_q {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘc : IsCompact Θ) (θ0 : Fin p → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ ϑ ∈ Θ, ∀ a, |ϑ a - θ0 a| ≤ T := by
  obtain ⟨r, hr⟩ := hΘc.isBounded.subset_closedBall θ0
  refine ⟨max r 0, le_max_right _ _, fun ϑ hϑ a => ?_⟩
  have h := hr hϑ
  rw [mem_closedBall, dist_eq_norm] at h
  have := norm_le_pi_norm (ϑ - θ0) a
  rw [Pi.sub_apply, Real.norm_eq_abs] at this
  linarith [le_max_left r 0]

set_option maxHeartbeats 2000000 in
/-- **`ass:ident` on the concrete model of `cor_verify_a_multi_main1b`** (the `retΘ` extension, designs `T_{n+1}`),
`τ` and several boundary coordinates: `identAss_multi` with the two-sided directional bound
`Iθ_sub_quad_two_sided` (`𝒜 ≻ 0`) shifted to `Kₙ = n+1`. Extra hypotheses: the scale structure
`ℓ(ϑ) = (τ-τ₀) + ℓ(τ₀,θ)` on `Θ`, `(τ₀,θ) ∈ Θ` for `ϑ ∈ Θ`, and `H` compact convex with nonempty intrinsic
interior. -/
theorem identAss_ret_multi (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E} {Θ : Set (Fin (q + 1) → ℝ)}
    (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hΘproj : ∀ ϑ ∈ Θ, P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ ∈ Θ)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω)
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) :
    IdentAss (P1ScoreFamily.model ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
      (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' ((P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR)
        (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))) H := by
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ) with hDr
  set Pe := Dr.extend R hR with hPe
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := ret_ℓ_truth_q P Dr hR
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  -- the density part of `gd-ass:boundary`
  have hs2 : 2 * (Pe.s / 2) = Pe.s := by ring
  have hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω)) (Pe.s / 2) :=
    ⟨by rw [hs2]; exact Pe.s_gt,
      ⟨Pe.c0, Pe.C0, Pe.c0_pos, fun ω => ⟨by rw [hs2]; exact Pe.lo ω, by rw [hs2]; exact Pe.hi ω⟩⟩,
      fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε⟩
  obtain ⟨clo, hclo, Cup, hquad⟩ := P1ScoreFamily.Iθ_sub_quad_two_sided Pe Fin.succ hd hx hD hfr hvol hxD hdes hDen
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
  have hquad' : ∀ᶠ n in atTop, ∀ w : Fin q → ℝ,
      clo * (∑ i, w i ^ 2) * Real.log ((fun n => n + 1) n : ℕ) ≤
        w ⬝ᵥ ((Pe.Iθ (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) n).submatrix
          Fin.succ Fin.succ *ᵥ w) ∧
      w ⬝ᵥ ((Pe.Iθ (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) n).submatrix
          Fin.succ Fin.succ *ᵥ w) ≤ Cup * (∑ i, w i ^ 2) * Real.log ((fun n => n + 1) n : ℕ) :=
    (tendsto_add_atTop_nat 1).eventually hquad
  -- `Θ ⊆ W`
  have hΘW : ∀ ϑ ∈ Θ, ϑ ∈ Dr.W := fun ϑ hϑ => by
    obtain ⟨ε, hε, hW⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hW ϑ hϑ ϑ (by simpa using hε)
  have hη0R : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  obtain ⟨T, hT0, hT⟩ := coord_bound_of_compact_q hΘc P.θ0
  have hscaleE : ∀ ϑ ∈ Θ, ∀ ω, Pe.ℓ ϑ Pe.η0 ω =
      (ϑ 0 - Pe.θ0 0) + Pe.ℓ (Pe.θ0 + P1ScoreFamily.bdir Pe.θ0 ϑ) Pe.η0 ω := by
    intro ϑ hϑ ω
    show Dr.ℓe R ϑ P.η0 ω = (ϑ 0 - P.θ0 0) + Dr.ℓe R (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω
    rw [Dr.ℓe_eq R hR (hΘW ϑ hϑ) hη0R, Dr.ℓe_eq R hR (hΘW _ (hΘproj ϑ hϑ)) hη0R]
    exact hscale ϑ hϑ ω
  exact Pe.identAss_multi hd (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) hD
    (fun n j => hxD (n + 1) j) (fun n => Nat.le_add_left 1 n)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (fun ω => (hsc 0 ω).trans (hu ω)) hγ' hclo
    hquad' hT0 (fun ϑ hϑ => hΘW _ (hΘproj ϑ hϑ)) hscaleE hT Dset _ _ _ (fun h hh => ⟨hH hh, hHR hh⟩) hHc hHv hη₀
    hint

set_option maxHeartbeats 2000000 in
/-- **`cor:verify`(a) for `τ` and several boundary coordinates with the nuisance, complete** (`supp/part1.tex`,
Corollary `cor:verify`(a): "Assumptions `ass:info` and `ass:ident` hold, and Theorem `M-thm:main1`(b) applies"), on
the concrete Part 1 model of `genmle_paper_F5` (the `retΘ` extension of `P : P1ScoreLocal' (q+1)` on `Θ'×H'`,
designs `T_{n+1}` of `ass:design` in `D`): coordinate `0` the scale `τ`, coordinates `j.succ` boundary coordinates
with `s_j = σ_j(ω̂)|ω|^{-d/2} + o(|ω|^{-d/2})` and `𝒜 = ∫_Sσσᵀ ≻ 0`. `ass:info` is derived (`cor_verify_a_multi`,
`ΔₙIₙΔₙ → Γ` with the paper's `Δₙ`), `ass:ident` is derived (`identAss_ret_multi`, `lem:gdkl` with the Gaussian
divergence), and the maximum-likelihood clause of `thm:main1`(b) follows. No named inputs: the hypotheses are the
paper's (`ass:L`(i)–(iii) on `Θ'×H'` with the scale structure `f_ϑ = e^{τ-τ₀}f_{(τ₀,θ)}`, `Θ` stable under
`ϑ ↦ (τ₀,θ)` (e.g. a box), `H ⊆ H'` compact convex with nonempty interior, `ass:design`). -/
theorem cor_verify_a_multi_main1b_full (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E} {Θ : Set (Fin (q + 1) → ℝ)}
    (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0) (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (hslow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      Real.exp (P.ℓ P.θ0 P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 (ω + ζ)) ≤ 1 + ε)
    (hΘproj : ∀ ϑ ∈ Θ, P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ ∈ Θ)
    (hscale : ∀ ϑ ∈ Θ, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Θ Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe M
  have hid := P.identAss_ret_multi hR hd hx hΘc hΘcv hΘU hΘ hD hfr hvol hxD hdes hu hγ hdiff hgrad hσm hσb hlim
    hA hslow hΘproj hscale hH hHR hHc hHv hη₀ hint
  obtain ⟨h1, h2⟩ := P.cor_verify_a_multi_main1b hR hd hx hΘc hΘcv hΘU hΘ hC2 hD hfr hvol hxD hdes hu hγ0 hγ hdiff
    hgrad hσm hσb hlim hA hslow hid hH hHR hηs
  exact ⟨h1, hid, h2⟩

end MLEJets.Bridge.P1ScoreLocal'
