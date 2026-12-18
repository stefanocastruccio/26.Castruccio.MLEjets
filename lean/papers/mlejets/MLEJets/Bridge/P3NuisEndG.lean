import MLEJets.Bridge.P3AssNJHg
import MLEJets.Bridge.L2ConditionsCEnd
import MLEJets.Bridge.P3PcKSymbAB

/-!
# (N) at the endpoint `η ∈ H` for `l2RepN`, from (H)(i) for `g` on `H'` (Assumptions A–B only on `U × H`)

The proof of `thm:nuislan` integrates `ass:H`(i) along the segment `[η₀,η] ⊆ H'` (`H'` convex). On `H' \ H` the
paper gives only `ass:H`(i), for its `f` (here `g`, `P3AssNJHg`), not Assumptions A–B, so the representation of the
model is not differentiated along the segment (as `l2RepN_hN1seg` does under `P3AssN`). Instead, pointwise in
`ξ`, the mean value inequality for `t ↦ g_{ϑ₀,t}(ξ)` on `[η₀,η]` and the growth bound
`g_{ϑ₀,t} ≤ e^{C_N|t-η₀|}g_{ϑ₀,η₀}` (`|∂_η log g| ≤ C_N`) give
`|g_{ϑ₀,η} - g_{ϑ₀,η₀}| ≤ |η-η₀|C_Ne^{C_N|η-η₀|}w_{γ'}g_{ϑ₀,η₀}` and
`|∂_ag_{ϑ₀,η} - ∂_ag_{ϑ₀,η₀}| ≤ |η-η₀|C_Ne^{C_N|η-η₀|}w_{γ'}w_ag_{ϑ₀,η₀}`; since `g = f` at `η₀, η ∈ H`, folding
(`fold_value_div_le`) gives the endpoint bounds `HN1end` of `l2RepN`.

* `foldSum_sub_dθ`; `g_le_exp_seg`;
* `l2RepN_hN1end_G`: `HN1end w' η` for `η ∈ H`, `C_s ≥ C_NC₁/c'·e^{C_N|η-η₀|}`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The folding is additive on score symbols at points of `Θ'`. -/
lemma foldSum_sub_dθ {p p' : P3Vec q × P3Vec r} (hp : p ∈ M.Θ') (hp' : p' ∈ M.Θ') (n : ℕ) (a : Fin q)
    (ξ : Fin d → ℝ) :
    foldSum (M.h n) (M.dθ p' a) ξ - foldSum (M.h n) (M.dθ p a) ξ =
      foldSum (M.h n) (fun y => M.dθ p' a y - M.dθ p a y) ξ := by
  unfold foldSum
  have hs : ∀ {p}, p ∈ M.Θ' → Summable fun k : Fin d → ℤ => M.dθ p a (ξ + (2 * π / M.h n) • intVec k) :=
    fun hp => (summable_norm_foldV (F := ℝ) (M.hh n) M.hAB.s_gt
      (fun y => by rw [Real.norm_eq_abs]; exact M.abs_d_le hp a y) ξ).of_norm
  rw [← (hs hp').tsum_sub (hs hp)]

/-- **Growth along the segment**: `g_{ϑ₀,t} ≤ g_{ϑ₀,η₀}e^{C_N|η-η₀|}` for `t ∈ [η₀,η]`. -/
lemma g_le_exp_seg (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) {η : P3Vec r} (hη : η ∈ H')
    {t : P3Vec r} (ht : t ∈ segment ℝ M.η0 η) (ξ : Fin d → ℝ) :
    g (M.ϑ0, t) ξ ≤ g (M.ϑ0, M.η0) ξ * exp (CN * ‖η - M.η0‖) := by
  have hθ := hJ.ϑ0_mem
  have h0' := hJ.H_sub hJ.η0_memH
  have hseg := hJ.convex.segment_subset h0' hη
  have hγ0 : 0 ≤ γ' := by linarith [hJ.γ'_gt, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h1 := le_mul_exp_of_norm_fderiv_le_mul (g := fun t => g (M.ϑ0, t) ξ) (g' := fun t => dηfJ (M.ϑ0, t) ξ)
    (K := CN) hJ.convex (fun t ht => hJ.pos _ hθ t ht ξ) (fun t ht => hJ.hasDeriv_fJ _ hθ t ht ξ)
    (fun t ht => (hJ.bd_fJ _ hθ t ht ξ).trans (by
      have hp := (hJ.pos _ hθ t ht ξ).le
      have heu : (1 + ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))‖) ^ (-γ') ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))])
          (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hJ.CN_nonneg heu) hp)) h0' (hseg ht)
  refine h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hJ.pos _ hθ _ h0' ξ).le)
  exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment ht) hJ.CN_nonneg

/-- **(N) at the endpoint `η ∈ H`** for `l2RepN C_s`, from (H)(i) for `g` on `H'` (`P3AssNJHg`), when
`C_s ≥ C_NC₁/c'·e^{C_N|η-η₀|}`: `|r_{0,η}| ≤ |η-η₀|C_NC₁/c'e^{C_N|η-η₀|}m_{γ'}` and
`|∂ₐr_{0,η} - ∂ₐr_{0,η₀}| ≤ |η-η₀|Mₐm_{γ'}` (mean value inequality pointwise in `ξ` along `[η₀,η] ⊆ H'`, then
`fold_value_div_le`; the model is read only at `η₀, η ∈ H`). -/
theorem l2RepN_hN1end_G (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) {η : P3Vec r} (hη : η ∈ H) {Cs : ℝ}
    (hCs : M.KN CN * exp (CN * ‖η - M.η0‖) ≤ Cs) : (M.l2RepN Cs).HN1end (wN γ') η := by
  set R := M.l2RepN Cs
  set D := ‖η - M.η0‖ with hDdef
  set Ex := exp (CN * D) with hExdef
  have hθ := hJ.ϑ0_mem
  have hη' := hJ.H_sub hη
  have h0' := hJ.H_sub hJ.η0_memH
  have hseg := hJ.convex.segment_subset h0' hη'
  have hmem : (M.ϑ0, η) ∈ M.Θ' := hJ.AB _ hθ η hη
  have hγ0 : 0 ≤ γ' := by linarith [hJ.γ'_gt, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hCN := hJ.CN_nonneg
  have hK := M.foldOneConst_pos
  have hcS : 0 < M.cS := by unfold cS; have := M.hAB.c_pos; positivity
  have hbase := M.sup_bounds M.mem0
  have hEx : 0 ≤ Ex := (exp_pos _).le
  have hA0 : 0 ≤ D * CN * Ex := by positivity
  have hg0 : ∀ ξ, 0 ≤ g (M.ϑ0, M.η0) ξ := fun ξ => (hJ.pos _ hθ _ h0' ξ).le
  have hgf0 : g (M.ϑ0, M.η0) = M.fθ (M.ϑ0, M.η0) := hJ.agree_f _ hθ _ hJ.η0_memH
  have hgfη : g (M.ϑ0, η) = M.fθ (M.ϑ0, η) := hJ.agree_f _ hθ _ hη
  have hgd0 : gd (M.ϑ0, M.η0) = M.dθ (M.ϑ0, M.η0) := hJ.agree_d _ hθ _ hJ.η0_memH
  have hgdη : gd (M.ϑ0, η) = M.dθ (M.ϑ0, η) := hJ.agree_d _ hθ _ hη
  -- pointwise bounds by the mean value inequality on `[η₀,η]`
  have hdf : ∀ ξ, |M.fθ (M.ϑ0, η) ξ - M.fθ (M.ϑ0, M.η0) ξ| ≤
      D * CN * Ex * wEnv γ' ξ * M.fθ (M.ϑ0, M.η0) ξ := fun ξ => by
    have hmv := (convex_segment M.η0 η).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun t => g (M.ϑ0, t) ξ) (f' := fun t => dηfJ (M.ϑ0, t) ξ)
      (C := CN * wEnv γ' ξ * (g (M.ϑ0, M.η0) ξ * Ex))
      (fun t ht => (hJ.hasDeriv_fJ _ hθ t (hseg ht) ξ).hasFDerivWithinAt)
      (fun t ht => by
        refine (hJ.bd_fJ _ hθ t (hseg ht) ξ).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (euclidW_le_wEnv hγ0 ξ) hCN) (g_le_exp_seg hJ hη' ht ξ)
          (hJ.pos _ hθ t (hseg ht) ξ).le (mul_nonneg hCN (wEnv_nonneg _ _)))
      (left_mem_segment ℝ M.η0 η) (right_mem_segment ℝ M.η0 η)
    rw [Real.norm_eq_abs] at hmv
    rw [← hgf0, ← hgfη]
    refine hmv.trans (le_of_eq ?_)
    rw [← hDdef]; ring
  have hdd : ∀ a ξ, |M.dθ (M.ϑ0, η) a ξ - M.dθ (M.ϑ0, M.η0) a ξ| ≤
      D * CN * Ex * wEnv (γ' + M.γ a) ξ * M.fθ (M.ϑ0, M.η0) ξ := fun a ξ => by
    have hmv := (convex_segment M.η0 η).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun t => gd (M.ϑ0, t) a ξ) (f' := fun t => dηdJ (M.ϑ0, t) a ξ)
      (C := CN * (wEnv γ' ξ * wEnv (M.γ a) ξ) * (g (M.ϑ0, M.η0) ξ * Ex))
      (fun t ht => (hJ.hasDeriv_dJ _ hθ t (hseg ht) a ξ).hasFDerivWithinAt)
      (fun t ht => by
        refine (hJ.bd_dJ _ hθ t (hseg ht) a ξ).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (euclidW_le_wEnv hγ0 ξ)
          (euclidW_le_wEnv (M.hAB.γ_nonneg a) ξ) (by positivity) (wEnv_nonneg _ _)) hCN)
          (g_le_exp_seg hJ hη' ht ξ) (hJ.pos _ hθ t (hseg ht) ξ).le
          (mul_nonneg hCN (mul_nonneg (wEnv_nonneg _ _) (wEnv_nonneg _ _))))
      (left_mem_segment ℝ M.η0 η) (right_mem_segment ℝ M.η0 η)
    rw [Real.norm_eq_abs] at hmv
    rw [← hgf0, ← hgd0, ← hgdη, wEnv_add]
    refine hmv.trans (le_of_eq ?_)
    rw [← hDdef]; ring
  refine ⟨D * CN * Ex * (foldOneConst M.C M.s d / M.cS), by positivity, Eventually.of_forall fun n x => ?_⟩
  set ω := WithLp.ofLp x.1
  have hZ : 0 < M.Zc n ω :=
    (fold_ratio_bounds hcS hbase.1 hbase.2 hbase.1 hbase.2 M.hAB.s_gt (M.hh n) (M.hh1 n) ω).1
  have hρ : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
  refine ⟨?_, fun a => ?_⟩
  · have hr : R.r n 0 η x = foldSum (M.h n) (fun y => M.fθ (M.ϑ0, η) y - M.fθ (M.ϑ0, M.η0) y) ω / M.Zc n ω := by
      rw [l2RepN_r, ptS_slice hmem, ← foldSum_sub_fθ (M := M) M.mem0 hmem]
      unfold Zc; rw [sub_div, div_self (a := foldSum (M.h n) (M.fθ (M.ϑ0, M.η0)) ω) hZ.ne']
    rw [hr, hρ]
    exact fold_value_div_le hcS hbase.1 hbase.2 hbase.1 hbase.2 M.hAB.s_gt hγ0 (M.hh n) (M.hh1 n) hA0 hdf ω
  · have hdr : ∀ e, (M.ϑ0, e) ∈ M.Θ' → R.dr n a 0 e x =
        M.Δ n a * (foldSum (M.h n) (M.dθ (M.ϑ0, e) a) ω / M.Zc n ω) := fun e he => by
      show M.DrC n 0 e x (Pi.single a 1) = _
      rw [DrC_single, ptS_slice he]; exact mul_div_assoc _ _ _
    have hM : R.M n a x = Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) := rfl
    show |R.dr n a 0 η x - R.dr n a 0 M.η0 x| ≤ D * (R.M n a x * wN γ' (R.ρ n x))
    rw [hdr η hmem, hdr M.η0 M.mem0, hM, hρ, ← mul_sub, ← sub_div, foldSum_sub_dθ M.mem0 hmem, abs_mul,
      abs_of_pos (M.Δ_pos n a)]
    have hv := fold_value_div_le (γ := γ' + M.γ a) hcS hbase.1 hbase.2 hbase.1 hbase.2 M.hAB.s_gt
      (add_nonneg hγ0 (M.hAB.γ_nonneg a)) (M.hh n) (M.hh1 n) hA0 (hdd a) ω
    rw [mEnv_add] at hv
    have hm0 := mEnv_nonneg (M.h n) (M.γ a) ω
    have hm1 := mEnv_nonneg (M.h n) γ' ω
    have hΔ := (M.Δ_pos n a).le
    have hD0 : 0 ≤ D := norm_nonneg _
    have hKE : D * CN * Ex * (foldOneConst M.C M.s d / M.cS) ≤ D * Cs := by
      have : CN * Ex * (foldOneConst M.C M.s d / M.cS) = M.KN CN * Ex := by unfold KN; ring
      calc D * CN * Ex * (foldOneConst M.C M.s d / M.cS) = D * (M.KN CN * Ex) := by rw [← this]; ring
        _ ≤ D * Cs := mul_le_mul_of_nonneg_left hCs hD0
    calc M.Δ n a * |foldSum (M.h n) (fun y => M.dθ (M.ϑ0, η) a y - M.dθ (M.ϑ0, M.η0) a y) ω / M.Zc n ω|
        ≤ M.Δ n a * (D * CN * Ex * (foldOneConst M.C M.s d / M.cS) *
          (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω)) := mul_le_mul_of_nonneg_left hv hΔ
      _ ≤ M.Δ n a * (D * Cs * (mEnv (M.h n) γ' ω * mEnv (M.h n) (M.γ a) ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKE (mul_nonneg hm1 hm0)) hΔ
      _ = D * (Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) * mEnv (M.h n) γ' ω) := by ring

end P3FoldModelAB

end MLEJets.Bridge
