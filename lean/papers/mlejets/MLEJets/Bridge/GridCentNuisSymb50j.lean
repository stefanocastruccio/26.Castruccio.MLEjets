import MLEJets.Bridge.GridCentNuisCnRep50h
import MLEJets.Bridge.P3CentRatio

/-!
# `lem:pc-symb`(c) for the centred model with nuisance: first-order folded symbol bounds uniform in `η ∈ H`

Paper: `supp/part3.tex`, `lem:pc-symb`(b)–(c) and `lem:pc-nuis`(i) (first-order part, (F2) on `𝒰 × H`).
Only Assumption H(i) (`AssHS`: `bd_th`, `bd_be`, `bd_L`, the log-scale structure) and Assumptions E–F at `η₀` are used.

* `AssHS.abs_pd_sub_le`: mean value in `η` for the raw scores `∂_v L_η(x,ω)` on the convex `H'`.
* `AssHS.abs_pd_centLin_sub_le`: `|∂_{A_he_a}L_η - ∂_{A_he_a}L_{η₀}| ≤ C_N D w_{γ'_a}Λ_h^{k_a}` for `η ∈ H`,
  `‖η - η₀‖ ≤ D` (the `τ`-parts cancel by the log-scale structure; the centred `β` direction is
  `e_β + 2log(1/h)e_τ`).
* **`AssHS.abs_pd_centLin_le_unif`**: one `A` with `|∂_{A_he_a}L_η(y,ω)| ≤ Aw_{γ'_a}Λ_h^{k_a}` for all `y ∈ U`,
  `η ∈ H` (Assumption F(i) at `η₀` and H(i); no uniformity clause of H(ii) needed).
* **`centNuisFold_ratio_le`**: one `K` with `|(∂_aF^c_{·,η})_h/f_h| ≤ KM^h_a` for all `0 < h ≤ 1`, all centred
  parameters in the near set `|β-β₀|log(1/h) ≤ 1`, all `η ∈ H`, all `ω` (`f = f_{ϑ₀,η₀}`): the first-order
  folded bound of `lem:pc-symb`(c), uniform in `η ∈ H`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

section nuisSymb

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

lemma AssHS.wEnvγ'_le_one (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (ω : Fin d → ℝ) :
    Partials19b.wEnv γ' ω ≤ 1 := by
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  unfold Partials19b.wEnv
  exact Real.rpow_le_one_of_one_le_of_nonpos (by
    have : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _
    linarith) (by linarith)

/-- Mean value in `η` for the raw score `∂_vL_η(x,ω)` on the convex `H'`. -/
lemma AssHS.abs_pd_sub_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {x : Jet p} (hx : x ∈ U)
    {η η' : P3Vec r} (hη : η ∈ H') (hη' : η' ∈ H') (v : Jet p) (ω : Fin d → ℝ) {B : ℝ}
    (hB : ∀ e ∈ H', ‖dηpd e x v ω‖ ≤ B) :
    |pd (L η) x v ω - pd (L η') x v ω| ≤ B * ‖η - η'‖ := by
  have h := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => pd (L e) x v ω)
    (f' := fun e => dηpd e x v ω) (C := B)
    (fun e he => (hH.hasDeriv_pd x hx e he v ω).hasFDerivWithinAt) hB hη' hη
  simpa [Real.norm_eq_abs] using h

/-- **The centred scores at `η` and at `η₀` differ by `C_N D w_{γ'_a}Λ_h^{k_a}`** (`η ∈ H`, `‖η-η₀‖ ≤ D`). -/
lemma AssHS.abs_pd_centLin_sub_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) {D : ℝ}
    (h : ℝ) {y : Jet p} (hy : y ∈ U) {η : P3Vec r} (hη : η ∈ H) (hD : ‖η - η0‖ ≤ D) (a : Fin (p + 2))
    (ω : Fin d → ℝ) :
    |pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω -
        pd (L η0) y (centLin h (EuclideanSpace.single a 1)) ω| ≤
      CN * D * (GaussianLean.wEnv (cgam γ a) ω * lamH h ω ^ ck a) := by
  have hd : ∀ e ∈ H, DifferentiableAt ℝ (fun z => L e z ω) y := fun e he =>
    (((hH.F e he).smooth ω).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hη0 := hH.η0_mem
  have hCN := hH.CN_nonneg
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hl := one_le_lamH h ω
  have hw1 := hH.wEnvγ'_le_one ω
  have hw0 := Partials19b.wEnv_nonneg γ' ω
  induction a using Fin.cases with
  | zero =>
    rw [pd_centLin_tau (hd η hη) (hH.logScale η hη), pd_centLin_tau (hd η0 hη0) (hH.logScale η0 hη0),
      sub_self, abs_zero]
    rw [cgam_tau, ck_tau, wEnv_zero', pow_zero, mul_one, mul_one]
    positivity
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      rw [pd_centLin_beta (hd η hη) (hH.logScale η hη), pd_centLin_beta (hd η0 hη0) (hH.logScale η0 hη0),
        add_sub_add_right_eq_sub, cgam_beta, ck_beta, wEnv_zero', pow_one, one_mul]
      have hB : ∀ e ∈ H', ‖dηpd e y eBe ω‖ ≤ CN := fun e he =>
        (hH.bd_be y hy e he ω).trans (by nlinarith)
      have := hH.abs_pd_sub_le hy (hH.H_sub hη) (hH.H_sub hη0) eBe ω hB
      calc _ ≤ CN * ‖η - η0‖ := this
        _ ≤ CN * D := mul_le_mul_of_nonneg_left hD hCN
        _ ≤ CN * D * lamH h ω := by nlinarith [mul_nonneg hCN hD0]
    | cast j =>
      rw [pd_centLin_theta (hd η hη) (hH.logScale η hη), pd_centLin_theta (hd η0 hη0) (hH.logScale η0 hη0),
        cgam_theta, ck_theta, pow_zero, mul_one]
      have hγj : 0 ≤ γ j := ((hH.F η0 hη0).order j).1
      have hwj := wEnvE_le_wEnv hγj ω
      have hwj0 := Partials19b.wEnv_nonneg (γ j) ω
      have hB : ∀ e ∈ H', ‖dηpd e y (eTh j) ω‖ ≤ CN * GaussianLean.wEnv (γ j) ω := fun e he =>
        (hH.bd_th y hy e he j ω).trans (mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left hwj0 hw1).trans hwj) hCN)
      have := hH.abs_pd_sub_le hy (hH.H_sub hη) (hH.H_sub hη0) (eTh j) ω hB
      have hW := GaussianLean.wEnv_nonneg (γ j) ω
      calc _ ≤ CN * GaussianLean.wEnv (γ j) ω * ‖η - η0‖ := this
        _ ≤ CN * GaussianLean.wEnv (γ j) ω * D := mul_le_mul_of_nonneg_left hD (mul_nonneg hCN hW)
        _ = CN * D * GaussianLean.wEnv (γ j) ω := by ring

/-- **The unfolded first-derivative bounds uniformly in `η ∈ H`**: `|∂_{A_he_a}L_η(y,ω)| ≤ Aw_{γ'_a}Λ_h^{k_a}`. -/
theorem AssHS.abs_pd_centLin_le_unif (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, 0 < h → ∀ y ∈ U, ∀ η ∈ H, ∀ a ω,
      |pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω| ≤
        A * GaussianLean.wEnv (cgam γ a) ω * lamH h ω ^ ck a := by
  obtain ⟨A, hA, hpd⟩ := abs_pd_centLin_le (hH.F η0 hH.η0_mem) hU (hH.logScale η0 hH.η0_mem)
  obtain ⟨R, hR⟩ := hH.H_compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hH.η0_mem)
  have hCN := hH.CN_nonneg
  refine ⟨A + CN * (R + ‖η0‖), by positivity, fun h hh y hy η hη a ω => ?_⟩
  have hD : ‖η - η0‖ ≤ R + ‖η0‖ := (norm_sub_le _ _).trans (add_le_add (hR η hη) le_rfl)
  have h1 := hpd h hh y hy a ω
  have h2 := hH.abs_pd_centLin_sub_le hU h hy hη hD a ω
  have := abs_sub_abs_le_abs_sub (pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω)
    (pd (L η0) y (centLin h (EuclideanSpace.single a 1)) ω)
  have e : (A + CN * (R + ‖η0‖)) * GaussianLean.wEnv (cgam γ a) ω * lamH h ω ^ ck a =
      A * GaussianLean.wEnv (cgam γ a) ω * lamH h ω ^ ck a +
        CN * (R + ‖η0‖) * (GaussianLean.wEnv (cgam γ a) ω * lamH h ω ^ ck a) := by ring
  rw [e]; linarith

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`lem:pc-symb`(c), first-order folded bound, uniformly in `η ∈ H`**: one `K` with
`|(∂_aF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_a` for `0 < h ≤ 1`, `ϑ^c` in the near set, `η ∈ H`, all `ω`; `f = f_{ϑ₀,η₀}`. -/
theorem centNuisFold_ratio_le_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ Knear → ∀ η ∈ H, ∀ (a : Fin (p + 2)) (ω : Fin d → ℝ),
      |foldSum h (fun ω' => Real.exp (L η (cent x₀.2.2 h v) ω') *
          pd (L η) (cent x₀.2.2 h v) (centLin h (EuclideanSpace.single a 1)) ω') ω /
          foldSum h (fun ω' => Real.exp (L η0 x₀ ω')) ω| ≤ K * centEnv γ h a ω := by
  have hE := hH.E η0 hH.η0_mem
  have hF := hH.F η0 hH.η0_mem
  have hLS := hH.logScale η0 hH.η0_mem
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set ε := (2 * x₀.2.2 - d) / 8
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((2 : ℕ) : ℝ) * ε + cmEps d x₀) := by
    simp only [ε, cmEps]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 2 * Knear) 2 hc (fun η => (hb η).1)
    (fun η => (hb η).2) hε he₀ (by linarith) has
  obtain ⟨A, hA, hpd⟩ := hH.abs_pd_centLin_le_unif hU
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K Knear hF hU hUc hx₀ hLS
  obtain ⟨K1, hK1, hL1⟩ := hH.exists_L_sub_le
  have hγ' := cgam_nonneg (fun j => (hF.order j).1)
  refine ⟨K' * (A * Real.exp K1 * Real.exp C₀), by positivity, fun h hh hh1 v hv hδ η hη a ω => ?_⟩
  set y := cent x₀.2.2 h v
  have hy : y ∈ U := hv.1.1
  set δ := (jetOf v).2.2 - x₀.2.2
  have hδε : |δ| < cmEps d x₀ / 2 := hv.2
  have he : 0 ≤ 2 * |δ| := by positivity
  have hee : 2 * |δ| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |δ| * Real.log (1 / h) ≤ 2 * Knear := by linarith
  have hlog := hC₀ h hh hh1 v hv hδ
  have hk : ck a ≤ 2 := (ck_le_one a).trans (by norm_num)
  have := hR (ck a) hk h hh hh1 (2 * |δ|) he hee heK (A * Real.exp K1) (cgam γ a) C₀
    (by positivity) (hγ' a)
    (fun ω' => Real.exp (L η0 y ω'))
    (fun ω' => Real.exp (L η y ω') * pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω')
    (fun ω' => Real.exp_pos _) hlog (fun ω' => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hx := hpd h hh y hy η hη a ω'
      have hLe : Real.exp (L η y ω') ≤ Real.exp K1 * Real.exp (L η0 y ω') := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hL1 η hη y hy ω')).2])
      have hW := GaussianLean.wEnv_nonneg (cgam γ a) ω'
      have hl := pow_nonneg (zero_le_one.trans (one_le_lamH h ω')) (ck a)
      calc Real.exp (L η y ω') * |pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω'|
          ≤ (Real.exp K1 * Real.exp (L η0 y ω')) *
              (A * GaussianLean.wEnv (cgam γ a) ω' * lamH h ω' ^ ck a) :=
            mul_le_mul hLe hx (abs_nonneg _) (by positivity)
        _ = A * Real.exp K1 * GaussianLean.wEnv (cgam γ a) ω' * lamH h ω' ^ ck a *
              Real.exp (L η0 y ω') := by ring) ω
  rw [← centEnv_eq] at this
  exact this

/-- **`lem:pc-symb`(c), first-order folded bound, uniformly in `η ∈ H`**: one `K` with
`|(∂_aF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_a` for `0 < h ≤ 1`, `ϑ^c` in the near set, `η ∈ H`, all `ω`; `f = f_{ϑ₀,η₀}`. -/
theorem centNuisFold_ratio_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ 1 → ∀ η ∈ H, ∀ (a : Fin (p + 2)) (ω : Fin d → ℝ),
      |foldSum h (fun ω' => Real.exp (L η (cent x₀.2.2 h v) ω') *
          pd (L η) (cent x₀.2.2 h v) (centLin h (EuclideanSpace.single a 1)) ω') ω /
          foldSum h (fun ω' => Real.exp (L η0 x₀ ω')) ω| ≤ K * centEnv γ h a ω := by
  apply centNuisFold_ratio_le_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

end nuisSymb

section nuisF2

open MeasureTheory GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `F_{0,η₀}` of the nuisance representation is `(f_{ϑ₀,η₀})_h`. -/
lemma cnF0_eq (n : ℕ) :
    cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n = foldE (h n) (fun ω => Real.exp (L η0 x₀ ω)) :=
  centSlice_F_zero hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hH.η0_mem n

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **The first-order symbol bound of the nuisance representation, uniformly in `η`** (`lem:pc-nuis`(i)):
on the near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ K₀}`, `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` for every `η`
(the slice at `η` is read at `cnH η ∈ H`). -/
theorem cnDr_bound_K (Knear : ℝ) (hKnear : 0 ≤ Knear) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear →
      ∀ (η : P3Vec r) (x : E × Fin 2) (a : Fin (p + 2)),
      |cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)| ≤
        K * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := by
  obtain ⟨K, hK, hR⟩ := centNuisFold_ratio_le_K Knear hKnear hH hU hUc hx₀
  refine ⟨K, hK, fun n u hu hδ η x a => ?_⟩
  set S := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  have hv : S.ptS n (WithLp.toLp 2 u) = S.pt n (WithLp.toLp 2 u) := by
    simp only [P3FoldModelN.ptS]; exact ite_eq_left hu
  have hmem : S.ptS n (WithLp.toLp 2 u) ∈ cmTheta d x₀ U (h n) := S.ptS_mem n _
  have hδ' : |(jetOf (S.ptS n (WithLp.toLp 2 u))).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by
    have e : (jetOf (S.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
        Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
      centModel_beta_sub (hH.E _ (cnH_mem hH.η0_mem η)) (hH.F _ (cnH_mem hH.η0_mem η)) hU hUc hx₀
        (hH.logScale _ (cnH_mem hH.η0_mem η)) N η Δ noise h m hΔ hh hh1 hm n u
    rw [hv, e]; exact hδ
  have hb := hR (h n) (hh n) (hh1 n) _ hmem hδ' (cnH H η0 η) (cnH_mem hH.η0_mem η) a (WithLp.ofLp x.1)
  unfold cnDr
  rw [FinRep.sum_smul_proj_single, cnF0_eq]
  show |Δ n a * foldSum (h n) (fun ω' => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u))) ω') *
      pd (L (cnH H η0 η)) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u)))
        (centLin (h n) (EuclideanSpace.single a 1)) ω') (WithLp.ofLp x.1) /
      foldSum (h n) (fun ω => Real.exp (L η0 x₀ ω)) (WithLp.ofLp x.1)| ≤ _
  rw [mul_div_assoc, abs_mul, abs_of_pos (hΔ n a)]
  have := mul_le_mul_of_nonneg_left hb (hΔ n a).le
  linarith

/-- **The first-order symbol bound of the nuisance representation, uniformly in `η`** (`lem:pc-nuis`(i)):
on the near set `{u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}`, `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` for every `η`
(the slice at `η` is read at `cnH η ∈ H`). -/
theorem cnDr_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n →
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 →
      ∀ (η : P3Vec r) (x : E × Fin 2) (a : Fin (p + 2)),
      |cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)| ≤
        K * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := by
  apply cnDr_bound_K (Knear := 1) (hKnear := zero_le_one)

/-- `x ↦ ∂_{u_a}r_{u,η}(x)` is measurable for every `u`, `η`. -/
lemma cnDr_measurable (n : ℕ) (u : Fin (p + 2) → ℝ) (η : P3Vec r) (a : Fin (p + 2)) :
    Measurable (fun x : E × Fin 2 => cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x (Pi.single a 1)) := by
  set S := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  have he : cnH H η0 η ∈ H := cnH_mem hH.η0_mem η
  have hv : S.ptS n (WithLp.toLp 2 u) ∈ cmTheta d x₀ U (h n) := S.ptS_mem n _
  have hg : Measurable (S.dθ n (S.ptS n (WithLp.toLp 2 u)) a) := by
    show Measurable fun ω => Real.exp (L (cnH H η0 η) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u))) ω) *
      pd (L (cnH H η0 η)) (cent x₀.2.2 (h n) (S.ptS n (WithLp.toLp 2 u))) (centLin (h n) (EuclideanSpace.single a 1)) ω
    exact ((hH.E _ he).cont _ hv.1.1).measurable.mul (measurable_pd_of_mem (hH.E _ he) (hH.F _ he) hU hv.1.1 _)
  unfold cnDr
  simp_rw [FinRep.sum_smul_proj_single]
  exact (((P3FoldModelN.foldE_meas hg (S.h n)).comp measurable_fst).const_mul _).div
    ((S0.F_zero_meas n).comp measurable_fst)

/-- **(F2) on `H` for the centred nuisance model with the `L²`-spectral atoms of `cnRep`** (`lem:pc-nuis`(i)):
`sup_{|u|≤T, η∈H} σ(∂_{u_a}R_{u,η}) → 0`, from `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` (`cnDr_bound`, uniform in `η`) and
`sup_ω Δ_aaM^h_a → 0` ((e3b) of the centred envelope system). Paper's assumptions only (Assumption H(i), E–F at
`η₀`, the envelope system of Assumption G). -/
theorem cnRep_hypF2 (Cs : ℝ) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ))).withL2Local
        (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)) dl Sig)).HypF2 H := by
  set R := cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  intro T a ε hε
  obtain ⟨K, hK, hb⟩ := cnDr_bound hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ)
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have hK1 : 0 < K + 1 := by linarith
  have he0 := cnH_mem hH.η0_mem η0
  have hball := centModel_ball_sub (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m hΔ hh
    hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T
  filter_upwards [hball, (hES a).e3b (ε / (K + 1)) (div_pos hε hK1)] with n hbn hen u hu η hη
  have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).2 fun i => ?_
    exact (PiLp.norm_apply_le u i).trans hu
  obtain ⟨hu1, hu2⟩ := hbn hu'
  show ‖l2Mat (R.ν n) (R.φ n) (R.dr n a u.ofLp η)‖ ≤ ε
  refine norm_l2Mat_le (R.ortho n)
    ⟨(cnDr_measurable hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u.ofLp η a).aestronglyMeasurable,
      ae_of_all _ fun x => ?_⟩ hε.le
  have h1 := hb n u.ofLp hu1 hu2 η x a
  have h2 := hen (WithLp.ofLp x.1)
  have h3 : 0 ≤ Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1) :=
    mul_nonneg (hΔ0 n a) (centEnv_nonneg _ a _)
  calc |R.dr n a u.ofLp η x| ≤ K * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) := h1
    _ ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul (by linarith) h2 h3 hK1.le
    _ = ε := by field_simp

end nuisF2

end MLEJets.Bridge
