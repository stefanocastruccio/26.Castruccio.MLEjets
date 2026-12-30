import MLEJets.Bridge.P3CentNuisRep
import MLEJets.Bridge.L2ConditionsCEnd

/-!
# Conditions (N) and the spectrum at `η ∈ H` for the centred model with nuisance

Paper: `supp/part3.tex`, `ass:H`(i) (unknown smoothness) and the (c)-conditions of `sec:lk-hyp` (`lem:pc-nuis`,
endpoint form) for `cnRep` (`P3CentNuisRep.lean`).

* `cn_L_diff`, `cn_pd_diff`: integrating `ass:H`(i) along `[η₀,η] ⊆ H'` (mean value inequality):
  `|log f_{ϑ₀,η} - log f_{ϑ₀,η₀}| ≤ C_N|η-η₀|w_{γ'}` and, in the centred directions,
  `|∂_{A_he_a}log f_{ϑ₀,η} - ∂_{A_he_a}log f_{ϑ₀,η₀}| ≤ C_N|η-η₀|w_{γ'}w_a` (the `2log(1/h)` of `∂_{β^c}` cancels:
  `∂_τ log f = 1` at `η` and `η₀`);
* `cn_F_eq`, `cn_dF_eq`, `cnF0_fold`: the folded densities and scores read off;
* `cnRep_hSpec`: the spectrum of `I + E_{0,η}` lies in `[e^{-K},e^K]` (`K = C_N sup_H|η-η₀|`);
* `cnRep_hN1end`: `HN1end w' η` for every `η ∈ H` once `C_s` exceeds an explicit constant: `|r_{0,η}| ≤ Km_{γ'}` and
  `|∂_ar_{0,η} - ∂_ar_{0,η₀}| ≤ |η-η₀|C_sΔ_aaM^h_am_{γ'}`, from the pointwise bounds and the folding bound
  `foldRatio_bound` (envelope `w_{γ'+γ_a}Λ_h^{k_a}`, which folds to `m_{γ'}M^h_a`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|e^t - 1| ≤ |t|e^{|t|}`. -/
lemma abs_exp_sub_one_le_mul_exp (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h3 : 1 ≤ Real.exp t := Real.one_le_exp ht
    rw [abs_of_nonneg (by linarith), abs_of_nonneg ht]
    nlinarith [Real.exp_pos t]
  · have h1 := Real.add_one_le_exp t
    have h3 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
    rw [abs_of_nonpos (by linarith), abs_of_nonpos ht]
    have : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    nlinarith

/-- The Euclidean weight is below the sup-norm weight: `(1+|ω|₂)^{-γ} ≤ (1+|ω|_∞)^{-γ}`. -/
lemma wEnvE_le {γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) : Partials19b.wEnv γ ω ≤ GaussianLean.wEnv γ ω := by
  unfold Partials19b.wEnv GaussianLean.wEnv
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_eNorm ω]) (by linarith)

section cnEnd

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

include hH hx₀ in
/-- **`ass:H`(i) integrated along `[η₀,η]`**: `|log f_{ϑ₀,η} - log f_{ϑ₀,η₀}| ≤ C_N|η-η₀|w_{γ'}`. -/
theorem cn_L_diff {η : P3Vec r} (hη : η ∈ H') (ω : Fin d → ℝ) :
    |L η x₀ ω - L η0 x₀ ω| ≤ CN * ‖η - η0‖ * Partials19b.wEnv γ' ω := by
  have h0 := hH.H_sub hH.η0_mem
  have key := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => L e x₀ ω)
    (f' := fun e => dηL e x₀ ω) (fun e he => (hH.hasDeriv_L x₀ hx₀ e he ω).hasFDerivWithinAt)
    (fun e he => hH.bd_L x₀ hx₀ e he ω) h0 hη
  rw [Real.norm_eq_abs] at key
  linarith [key, show CN * Partials19b.wEnv γ' ω * ‖η - η0‖ = CN * ‖η - η0‖ * Partials19b.wEnv γ' ω by ring]

include hH hx₀ in
/-- `ass:H`(i) for a raw `ϑ`-direction `v` with `‖∂_η∂_vL‖ ≤ B`, integrated along `[η₀,η]`. -/
theorem cn_pd_diff_dir {η : P3Vec r} (hη : η ∈ H') (v : Jet p) (ω : Fin d → ℝ) {B : ℝ}
    (hB : ∀ e ∈ H', ‖dηpd e x₀ v ω‖ ≤ B) :
    |pd (L η) x₀ v ω - pd (L η0) x₀ v ω| ≤ B * ‖η - η0‖ := by
  have h0 := hH.H_sub hH.η0_mem
  have key := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => pd (L e) x₀ v ω)
    (f' := fun e => dηpd e x₀ v ω) (fun e he => (hH.hasDeriv_pd x₀ hx₀ e he v ω).hasFDerivWithinAt) hB h0 hη
  rwa [Real.norm_eq_abs] at key

include hH hU hx₀ in
/-- **The centred scores at `η` and `η₀`**: `|∂_{A_he_a}log f_{ϑ₀,η} - ∂_{A_he_a}log f_{ϑ₀,η₀}| ≤ C_N|η-η₀|w_{γ'}w_a`
for `η ∈ H` (sup-norm weights). -/
theorem cn_pd_diff {η : P3Vec r} (hη : η ∈ H) (hh : ℝ) (a : Fin (p + 2)) (ω : Fin d → ℝ) :
    |pd (L η) x₀ (centLin hh (EuclideanSpace.single a 1)) ω - pd (L η0) x₀ (centLin hh (EuclideanSpace.single a 1)) ω| ≤
      CN * ‖η - η0‖ * (GaussianLean.wEnv γ' ω * GaussianLean.wEnv (cgam γ a) ω) := by
  have hγ' : 0 ≤ γ' := by have := hH.γ'_gt; have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have hd : ∀ e ∈ H, DifferentiableAt ℝ (fun y => L e y ω) x₀ := fun e he =>
    (((hH.F e he).smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)
  have hCN := hH.CN_nonneg
  have hw0 : 0 ≤ GaussianLean.wEnv γ' ω := GaussianLean.wEnv_nonneg _ _
  have hww := wEnvE_le (d := d) hγ' ω
  have hη' := hH.H_sub hη
  induction a using Fin.cases with
  | zero =>
    rw [pd_centLin_tau (hd η hη) (hH.logScale η hη), pd_centLin_tau (hd η0 hH.η0_mem) (hH.logScale η0 hH.η0_mem),
      sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hCN (norm_nonneg _)) (mul_nonneg hw0 (GaussianLean.wEnv_nonneg _ _))
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      rw [pd_centLin_beta (hd η hη) (hH.logScale η hη), pd_centLin_beta (hd η0 hH.η0_mem) (hH.logScale η0 hH.η0_mem),
        cgam_beta, GaussianLean.wEnv_zero', mul_one, add_sub_add_right_eq_sub]
      refine (cn_pd_diff_dir hH hx₀ hη' eBe ω (fun e he => (hH.bd_be x₀ hx₀ e he ω).trans
        (mul_le_mul_of_nonneg_left hww hCN))).trans (le_of_eq (by ring))
    | cast j =>
      rw [pd_centLin_theta (hd η hη) (hH.logScale η hη), pd_centLin_theta (hd η0 hH.η0_mem) (hH.logScale η0 hH.η0_mem),
        cgam_theta]
      have hγj : 0 ≤ γ j := ((hH.F η0 hH.η0_mem).order j).1
      refine (cn_pd_diff_dir hH hx₀ hη' (eTh j) ω (fun e he => (hH.bd_th x₀ hx₀ e he j ω).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hww (wEnvE_le hγj ω) (Real.rpow_nonneg (by linarith [eNorm_nonneg ω]) _)
          hw0) hCN))).trans (le_of_eq (by ring))

end cnEnd

section cnEndRep

open Classical

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

lemma cn_fθ0 {e : P3Vec r} (he : e ∈ H) (n : ℕ) (ξ : Fin d → ℝ) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).fθ n
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).ϑ0 ξ = Real.exp (L e x₀ ξ) := by
  show Real.exp (L (cnH H η0 e) (cent x₀.2.2 (h n) (ofJet x₀)) ξ) = _
  rw [cent_ofJet, cnH_of_mem he]

lemma cn_dθ0 {e : P3Vec r} (he : e ∈ H) (n : ℕ) (a : Fin (p + 2)) (ξ : Fin d → ℝ) :
    (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).dθ n
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).ϑ0 a ξ =
      Real.exp (L e x₀ ξ) * pd (L e) x₀ (centLin (h n) (EuclideanSpace.single a 1)) ξ := by
  show Real.exp (L (cnH H η0 e) (cent x₀.2.2 (h n) (ofJet x₀)) ξ) *
    pd (L (cnH H η0 e)) (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ξ = _
  rw [cent_ofJet, cnH_of_mem he]

lemma cn_F_eq {e : P3Vec r} (he : e ∈ H) (n : ℕ) (ω : E) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 e ω =
      foldSum (h n) (fun ξ => Real.exp (L e x₀ ξ)) (WithLp.ofLp ω) := by
  show (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n 0 e ω = _
  rw [P3FoldModelN.toFoldCov_F_zero]
  show foldSum _ _ _ = _
  congr 1
  funext ξ
  exact cn_fθ0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he n ξ

lemma cnF0_fold (n : ℕ) (ω : E) :
    cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ω =
      foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp ω) := by
  rw [show cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n ω =
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 η0 ω from
      (cnF_eta0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n 0 ω).symm]
  exact cn_F_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem n ω

lemma cn_dF_eq {e : P3Vec r} (he : e ∈ H) (n : ℕ) (a : Fin (p + 2)) (ω : E) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n e a ω =
      foldSum (h n) (fun ξ => Real.exp (L e x₀ ξ) * pd (L e) x₀ (centLin (h n) (EuclideanSpace.single a 1)) ξ)
        (WithLp.ofLp ω) := by
  show foldSum _ _ _ = _
  congr 1
  funext ξ
  exact cn_dθ0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he n a ξ

include hH hU hUc hx₀ noise hΔ hh hh1 hm in
lemma cn_summable_f {e : P3Vec r} (he : e ∈ H) (n : ℕ) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => Real.exp (L e x₀ (ω + (2 * π / h n) • intVec q)) := by
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e
  refine summable_fold_of_le (C := M.B n) (hh n) (M.s_gt n) (fun ξ => (Real.exp_pos _).le) (fun ξ => ?_) ω
  rw [← cn_fθ0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he n ξ]
  exact M.hi n _ (M.mem0 n) ξ

include hH hU hUc hx₀ noise hΔ hh hh1 hm in
lemma cn_summable_d {e : P3Vec r} (he : e ∈ H) (n : ℕ) (a : Fin (p + 2)) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => Real.exp (L e x₀ (ω + (2 * π / h n) • intVec q)) *
      pd (L e) x₀ (centLin (h n) (EuclideanSpace.single a 1)) (ω + (2 * π / h n) • intVec q) := by
  set M := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e
  refine Summable.of_abs (summable_fold_of_le (C := M.B n) (hh n) (M.s_gt n) (g := fun ξ => |Real.exp (L e x₀ ξ) *
    pd (L e) x₀ (centLin (h n) (EuclideanSpace.single a 1)) ξ|) (fun ξ => abs_nonneg _) (fun ξ => ?_) ω)
  rw [← cn_dθ0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he n a ξ]
  exact M.dhi n _ (M.mem0 n) a ξ

include hH hx₀ in
/-- Pointwise ratio bounds from `ass:H`(i): `e^{-C_N|η-η₀|} ≤ f_{ϑ₀,η}/f_{ϑ₀,η₀} ≤ e^{C_N|η-η₀|}`. -/
lemma cn_ratio_pt {η : P3Vec r} (hη : η ∈ H) (ξ : Fin d → ℝ) :
    Real.exp (-(CN * ‖η - η0‖)) * Real.exp (L η0 x₀ ξ) ≤ Real.exp (L η x₀ ξ) ∧
      Real.exp (L η x₀ ξ) ≤ Real.exp (CN * ‖η - η0‖) * Real.exp (L η0 x₀ ξ) := by
  have hγ' : 0 ≤ γ' := by have := hH.γ'_gt; have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have h1 := cn_L_diff hH hx₀ (hH.H_sub hη) ξ
  have hw := Partials19b.wEnv_le_one hγ' ξ
  have hK : CN * ‖η - η0‖ * Partials19b.wEnv γ' ξ ≤ CN * ‖η - η0‖ :=
    mul_le_of_le_one_right (mul_nonneg hH.CN_nonneg (norm_nonneg _)) hw
  rw [abs_le] at h1
  rw [← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- **The spectrum at `η ∈ H`**: `1 + r_{0,η} = F_{0,η}/F_{0,η₀} ∈ [e^{-K},e^K]`, `K = C_N|η-η₀|`. -/
theorem cnRep_hSpec (Cs : ℝ) {η : P3Vec r} (hη : η ∈ H) :
    (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HSpec η := by
  set R := cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  set K := CN * ‖η - η0‖
  have hr : ∀ n x, Real.exp (-K) ≤ 1 + R.r n 0 η x ∧ 1 + R.r n 0 η x ≤ Real.exp K := by
    intro n x
    rw [cnRep_r, WithLp.toLp_zero, cn_F_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη,
      cnF0_fold hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm, add_sub_cancel]
    set ω := WithLp.ofLp x.1
    have hs0 := cn_summable_f hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem n ω
    have hs := cn_summable_f hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη n ω
    have hpos : 0 < foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω :=
      hs0.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    have hlo : Real.exp (-K) * foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω ≤
        foldSum (h n) (fun ξ => Real.exp (L η x₀ ξ)) ω := by
      unfold foldSum; rw [← tsum_mul_left]
      exact hs0.mul_left _ |>.tsum_le_tsum (fun q => (cn_ratio_pt hH hx₀ hη _).1) hs
    have hhi : foldSum (h n) (fun ξ => Real.exp (L η x₀ ξ)) ω ≤
        Real.exp K * foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω := by
      unfold foldSum; rw [← tsum_mul_left]
      exact hs.tsum_le_tsum (fun q => (cn_ratio_pt hH hx₀ hη _).2) (hs0.mul_left _)
    exact ⟨(le_div_iff₀ hpos).2 hlo, (div_le_iff₀ hpos).2 hhi⟩
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Eventually.of_forall fun n i => ?_⟩
  have hb : BddSymb (R.ν n) (R.r n 0 η) (Real.exp K + 1) :=
    ⟨(cnRep_regC hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs η).2.1 n, ae_of_all _ fun x => by
      have h1 := hr n x
      have := Real.exp_pos (-K)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]⟩
  exact R.eigen_of_range hb (ae_of_all _ (hr n)) i

/-- **(N) in endpoint form at every `η ∈ H`** for `cnRep C_s`, `C_s` beyond an explicit constant: with
`w' = (1+|t|)^{-γ'}` and `ρ = dist(ω,Λ_h^*)` (`w'(ρ) = m_{γ'}`), `|r_{0,η}| ≤ Km_{γ'}` and
`|∂_ar_{0,η} - ∂_ar_{0,η₀}| ≤ |η-η₀|C_sΔ_aaM^h_am_{γ'}`. Pointwise: `|f_η - f_{η₀}| ≤ C_N|η-η₀|e^{C_ND}w_{γ'}f_{η₀}` and
`|f_η∂_{a}log f_η - f_{η₀}∂_{a}log f_{η₀}| ≤ |η-η₀|A₂w_{γ'+γ_a}Λ_h^{k_a}f_{η₀}` (`cn_L_diff`, `cn_pd_diff`, F(i) at `η₀`);
folding: `foldRatio_bound` at the single density `f_{η₀}` (Assumption E at `η₀`). -/
theorem cnRep_hN1end :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ Cs, Kn ≤ Cs → ∀ η ∈ H,
      (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HN1end (wN γ') η := by
  have hη0 := hH.η0_mem
  have hγ' : 0 ≤ γ' := by have := hH.γ'_gt; have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
  have hCN := hH.CN_nonneg
  obtain ⟨D, hD⟩ := hH.H_compact.isBounded.subset_closedBall η0
  have hDη : ∀ η ∈ H, ‖η - η0‖ ≤ D := fun η hη => by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hD hη)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hDη η0 hη0)
  have hE0 := hH.E η0 hη0
  have hF0 := hH.F η0 hη0
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE0
  have hdec := hE0.decay
  set ε := (2 * x₀.2.2 - d) / 4
  have hε : 0 < ε := by simp only [ε]; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((1 : ℕ) : ℝ) * ε + 0) := by simp only [ε]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 0) 1 hc (fun ξ => (hb ξ).1) (fun ξ => (hb ξ).2)
    hε le_rfl le_rfl has
  obtain ⟨Apd, hApd, hpd⟩ := abs_pd_centLin_le hF0 hU (hH.logScale η0 hη0)
  set A1 := CN * D * Real.exp (CN * D)
  set A2 := CN * Real.exp (CN * D) * (Apd + CN * D) + CN
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  refine ⟨K' * A2, mul_nonneg hK' hA2, fun Cs hCs η hη => ⟨K' * A1, mul_nonneg hK' hA1, Eventually.of_forall
    fun n x => ?_⟩⟩
  set R := cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs
  set ω := WithLp.ofLp x.1
  set f0 : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (L η0 x₀ ξ)
  set fη : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (L η x₀ ξ)
  have hs0 := cn_summable_f hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη0 n ω
  have hsη := cn_summable_f hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη n ω
  have hpos : 0 < foldSum (h n) f0 ω := hs0.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have hρ : wN γ' (R.ρ n x) = mEnv (h n) γ' ω := wN_l2RhoD γ' h n x
  have hlogF : ∀ ξ, |Real.log (f0 ξ / f0 ξ)| ≤ 0 + 0 * lamH (h n) ξ := fun ξ => by
    rw [div_self (Real.exp_pos _).ne', Real.log_one, abs_zero]; simp
  have hdist := hDη η hη
  -- `|f_η - f_{η₀}| ≤ C_N|η-η₀|e^{C_ND}w_{γ'}f_{η₀}`
  have hfd : ∀ ξ, |fη ξ - f0 ξ| ≤ CN * ‖η - η0‖ * Real.exp (CN * D) * GaussianLean.wEnv γ' ξ * f0 ξ := fun ξ => by
    have h1 := cn_L_diff hH hx₀ (hH.H_sub hη) ξ
    have hw := wEnvE_le (d := d) hγ' ξ
    have hw1 := Partials19b.wEnv_le_one hγ' ξ
    have ht : |L η x₀ ξ - L η0 x₀ ξ| ≤ CN * D := h1.trans (by
      calc CN * ‖η - η0‖ * Partials19b.wEnv γ' ξ ≤ CN * ‖η - η0‖ * 1 :=
            mul_le_mul_of_nonneg_left hw1 (mul_nonneg hCN (norm_nonneg _))
        _ ≤ CN * D := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hdist hCN)
    have e : fη ξ - f0 ξ = f0 ξ * (Real.exp (L η x₀ ξ - L η0 x₀ ξ) - 1) := by
      simp only [fη, f0]; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 := abs_exp_sub_one_le_mul_exp (L η x₀ ξ - L η0 x₀ ξ)
    have h3 : |L η x₀ ξ - L η0 x₀ ξ| * Real.exp |L η x₀ ξ - L η0 x₀ ξ| ≤
        CN * ‖η - η0‖ * GaussianLean.wEnv γ' ξ * Real.exp (CN * D) :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hCN (norm_nonneg _))))
        (Real.exp_le_exp.2 ht) (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hCN (norm_nonneg _)) (GaussianLean.wEnv_nonneg _ _))
    calc f0 ξ * |Real.exp (L η x₀ ξ - L η0 x₀ ξ) - 1| ≤ f0 ξ *
          (CN * ‖η - η0‖ * GaussianLean.wEnv γ' ξ * Real.exp (CN * D)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
      _ = _ := by ring
  constructor
  · -- `r_{0,η}`
    have e : R.r n 0 η x = foldSum (h n) (fun ξ => fη ξ - f0 ξ) ω / foldSum (h n) f0 ω := by
      rw [cnRep_r, WithLp.toLp_zero, cn_F_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη,
        cnF0_fold hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm]
      have hsub : foldSum (h n) (fun ξ => fη ξ - f0 ξ) ω = foldSum (h n) fη ω - foldSum (h n) f0 ω :=
        hsη.tsum_sub hs0
      rw [hsub, sub_div, div_self hpos.ne']
    rw [e, hρ]
    have key := hR 0 (Nat.zero_le _) (h n) (hh n) (hh1 n) 0 le_rfl le_rfl (by simp) A1 γ' 0 hA1 hγ' f0
      (fun ξ => fη ξ - f0 ξ) (fun ξ => Real.exp_pos _) hlogF (fun ξ => by
        rw [pow_zero, mul_one]
        refine (hfd ξ).trans ?_
        have hw0 := GaussianLean.wEnv_nonneg γ' ξ
        have := (Real.exp_pos (L η0 x₀ ξ)).le
        calc CN * ‖η - η0‖ * Real.exp (CN * D) * GaussianLean.wEnv γ' ξ * f0 ξ ≤
            CN * D * Real.exp (CN * D) * GaussianLean.wEnv γ' ξ * f0 ξ := by gcongr
          _ = _ := rfl) ω
    rw [Real.exp_zero, mul_one, pow_zero, mul_one] at key
    exact key
  · -- `∂_ar_{0,η} - ∂_ar_{0,η₀}`
    intro a
    have hk := ck_le_one a
    have hga : 0 ≤ cgam γ a := cgam_nonneg (fun j => (hF0.order j).1) a
    set cl := centLin (h n) (EuclideanSpace.single a (1 : ℝ))
    set g0 : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (L η0 x₀ ξ) * pd (L η0) x₀ cl ξ
    set gη : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (L η x₀ ξ) * pd (L η) x₀ cl ξ
    have hsd0 := cn_summable_d hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη0 n a ω
    have hsdη := cn_summable_d hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη n a ω
    have e : R.dr n a 0 η x - R.dr n a 0 R.η₀ x =
        Δ n a * (foldSum (h n) (fun ξ => gη ξ - g0 ξ) ω / foldSum (h n) f0 ω) := by
      rw [cnRep_dr0, cnRep_dr0, cnRep_η₀, cn_dF_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη,
        cn_dF_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη0, cnF0_fold hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm]
      have hsub : foldSum (h n) (fun ξ => gη ξ - g0 ξ) ω = foldSum (h n) gη ω - foldSum (h n) g0 ω :=
        hsdη.tsum_sub hsd0
      rw [hsub]
      ring
    have hG : ∀ ξ, |gη ξ - g0 ξ| ≤ ‖η - η0‖ * A2 * GaussianLean.wEnv (γ' + cgam γ a) ξ *
        lamH (h n) ξ ^ ck a * f0 ξ := fun ξ => by
      have hl1 : 1 ≤ lamH (h n) ξ := one_le_lamH _ _
      have hlk : 1 ≤ lamH (h n) ξ ^ ck a := one_le_pow₀ hl1
      have hw' := GaussianLean.wEnv_nonneg γ' ξ
      have hwa := GaussianLean.wEnv_nonneg (cgam γ a) ξ
      have hw'1 := GaussianLean.wEnv_le_one hγ' ξ
      have hf0p := (Real.exp_pos (L η0 x₀ ξ)).le
      have hp0 := hpd (h n) (hh n) x₀ hx₀ a ξ
      have hpdd := cn_pd_diff hH hU hx₀ hη (h n) a ξ
      have hpη : |pd (L η) x₀ cl ξ| ≤ (Apd + CN * D) * GaussianLean.wEnv (cgam γ a) ξ * lamH (h n) ξ ^ ck a := by
        have h1 : |pd (L η) x₀ cl ξ| ≤ |pd (L η0) x₀ cl ξ| + |pd (L η) x₀ cl ξ - pd (L η0) x₀ cl ξ| := by
          have := abs_add_le (pd (L η0) x₀ cl ξ) (pd (L η) x₀ cl ξ - pd (L η0) x₀ cl ξ)
          rwa [add_sub_cancel] at this
        have h2 : |pd (L η) x₀ cl ξ - pd (L η0) x₀ cl ξ| ≤ CN * D * GaussianLean.wEnv (cgam γ a) ξ *
            lamH (h n) ξ ^ ck a := by
          refine hpdd.trans ?_
          calc CN * ‖η - η0‖ * (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ) ≤
              CN * D * (1 * GaussianLean.wEnv (cgam γ a) ξ) := by gcongr
            _ ≤ CN * D * GaussianLean.wEnv (cgam γ a) ξ * lamH (h n) ξ ^ ck a := by
              rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hlk
        nlinarith
      have e2 : gη ξ - g0 ξ = (fη ξ - f0 ξ) * pd (L η) x₀ cl ξ + f0 ξ * (pd (L η) x₀ cl ξ - pd (L η0) x₀ cl ξ) := by
        simp only [gη, g0, fη, f0]; ring
      rw [e2, GaussianLean.wEnv_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hf0p]
      have t1 : |fη ξ - f0 ξ| * |pd (L η) x₀ cl ξ| ≤ ‖η - η0‖ * (CN * Real.exp (CN * D) * (Apd + CN * D)) *
          (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ) * lamH (h n) ξ ^ ck a * f0 ξ := by
        calc |fη ξ - f0 ξ| * |pd (L η) x₀ cl ξ| ≤ (CN * ‖η - η0‖ * Real.exp (CN * D) *
              GaussianLean.wEnv γ' ξ * f0 ξ) * ((Apd + CN * D) * GaussianLean.wEnv (cgam γ a) ξ *
                lamH (h n) ξ ^ ck a) := mul_le_mul (hfd ξ) hpη (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t2 : f0 ξ * |pd (L η) x₀ cl ξ - pd (L η0) x₀ cl ξ| ≤ ‖η - η0‖ * CN *
          (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ) * lamH (h n) ξ ^ ck a * f0 ξ := by
        calc f0 ξ * |pd (L η) x₀ cl ξ - pd (L η0) x₀ cl ξ| ≤
            f0 ξ * (CN * ‖η - η0‖ * (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ)) :=
              mul_le_mul_of_nonneg_left hpdd hf0p
          _ ≤ f0 ξ * (CN * ‖η - η0‖ * (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ) *
              lamH (h n) ξ ^ ck a) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hlk) hf0p
          _ = _ := by ring
      calc _ ≤ ‖η - η0‖ * (CN * Real.exp (CN * D) * (Apd + CN * D)) *
            (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ) * lamH (h n) ξ ^ ck a * f0 ξ +
          ‖η - η0‖ * CN * (GaussianLean.wEnv γ' ξ * GaussianLean.wEnv (cgam γ a) ξ) * lamH (h n) ξ ^ ck a * f0 ξ :=
            add_le_add t1 t2
        _ = _ := by simp only [A2]; ring
    have key := hR (ck a) hk (h n) (hh n) (hh1 n) 0 le_rfl le_rfl (by simp) (‖η - η0‖ * A2) (γ' + cgam γ a) 0
      (mul_nonneg (norm_nonneg _) hA2) (add_nonneg hγ' hga) f0 (fun ξ => gη ξ - g0 ξ) (fun ξ => Real.exp_pos _)
      hlogF hG ω
    rw [Real.exp_zero, mul_one, mEnv_add, mul_assoc (mEnv (h n) γ' ω), ← centEnv_eq] at key
    rw [e, hρ, cnRep_η₀, abs_mul, abs_of_pos (hΔ n a)]
    have hM : R.M n a x = Cs * (Δ n a * centEnv γ (h n) a ω) := rfl
    rw [hM]
    have hce := centEnv_nonneg (γ := γ) (h n) a ω
    have hme := mEnv_nonneg (h n) γ' ω
    calc Δ n a * |foldSum (h n) (fun ξ => gη ξ - g0 ξ) ω / foldSum (h n) f0 ω| ≤
        Δ n a * (K' * (‖η - η0‖ * A2) * (mEnv (h n) γ' ω * centEnv γ (h n) a ω)) :=
          mul_le_mul_of_nonneg_left key (hΔ n a).le
      _ = ‖η - η0‖ * ((K' * A2) * (Δ n a * centEnv γ (h n) a ω) * mEnv (h n) γ' ω) := by ring
      _ ≤ ‖η - η0‖ * (Cs * (Δ n a * centEnv γ (h n) a ω) * mEnv (h n) γ' ω) := by
          gcongr
          exact mul_nonneg (hΔ n a).le hce

end cnEndRep

end MLEJets.Bridge
