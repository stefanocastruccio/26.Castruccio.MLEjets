import MLEJets.Bridge.GridCentNuisSymb50j
import MLEJets.Bridge.GridSliceModel

/-!
# `lem:pc-symb`(b)–(c) second order, uniformly in `η ∈ H` (centred model with nuisance)

Paper: `supp/part3.tex`, `lem:pc-symb`(b), `lem:pc-nuis`(iii) ("the second-order bounds of (E) follow from
Lemma pc-symb(b) for the model at `η' ∈ K ⊂ H` and `f_{u,η',h} ≤ Cf_{0,h}`"). The second-order bounds need
Assumption F(ii) at every `η ∈ H` **with one constant** (ass:H(ii), "constants that do not depend on `η`"), i.e.
`AssHSU.second_unif`; the bare `AssHS` gives a constant for each `η` only.

* **`AssHSU.abs_pd2_centLin_le_unif`**: one `A` with `|∂_{A_he_b}∂_{A_he_a}L_η(y,ω)| ≤ Aw_{γ'_a+γ'_b}` for all
  `y ∈ U`, `η ∈ H`.
* **`centNuisFold_ratio2_le`**: one `K` with `|(∂_a∂_bF^c_{·,η})_h/f_h| ≤ KM^h_aM^h_b` for all `0 < h ≤ 1`, all
  centred parameters of the near set, all `η ∈ H`, all `ω` (`f = f_{ϑ₀,η₀}`): the second-order folded bound of
  (E) on the near region × `H`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

section nuisSymb2

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The unfolded second-derivative bounds, uniformly in `η ∈ H`** (Assumption F(ii) with one constant). -/
theorem AssHSU.abs_pd2_centLin_le_unif (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, ∀ y ∈ U, ∀ η ∈ H, ∀ a b ω,
      |pd2 (L η) y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω| ≤
        A * GaussianLean.wEnv (cgam γ a + cgam γ b) ω := by
  obtain ⟨C, hC⟩ := hH.second_unif
  refine ⟨|C|, abs_nonneg C, fun h y hy η hη a b ω => ?_⟩
  have hF := hH.F η hη
  have hLS := hH.logScale η hη
  obtain ⟨t, ht⟩ := centLin_eq_cdir h a
  obtain ⟨t', ht'⟩ := centLin_eq_cdir h b
  have hD : ∀ z w, pd2 (L η) y z w ω = fderiv ℝ (fderiv ℝ (fun x => L η x ω)) y z w :=
    fun z w => pd2_eq_D2 hF.smooth hU hy z w ω
  have h1 : ∀ w, fderiv ℝ (fderiv ℝ (fun x => L η x ω)) y eTau w = 0 := fun w => by
    rw [← hD]; exact pd2_tau_left hLS y w ω
  have h2 : ∀ z, fderiv ℝ (fderiv ℝ (fun x => L η x ω)) y z eTau = 0 := fun z => by
    rw [← hD]; exact pd2_tau_right hLS y z ω
  have e : pd2 (L η) y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω =
      pd2 (L η) y (cdir b) (cdir a) ω := by
    rw [ht, ht', hD, hD]
    simp [h1, h2]
  rw [e]
  exact abs_pd2_cdir_le hF hU (hC η hη) hy a b ω

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`lem:pc-symb`(b)–(c), second-order folded bound, uniformly in `η ∈ H`**: one `K` with
`|(∂_a∂_bF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_aM^h_b`, `f = f_{ϑ₀,η₀}`. -/
theorem centNuisFold_ratio2_le_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ Knear → ∀ η ∈ H, ∀ (a b : Fin (p + 2)) (ω : Fin d → ℝ),
      |foldSum h (centD2 (L η) x₀.2.2 h v a b) ω / foldSum h (fun ω' => Real.exp (L η0 x₀ ω')) ω| ≤
        K * (centEnv γ h a ω * centEnv γ h b ω) := by
  have hH0 := hH.toAssHS
  have hE := hH0.E η0 hH0.η0_mem
  have hF := hH0.F η0 hH0.η0_mem
  have hLS := hH0.logScale η0 hH0.η0_mem
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set ε := (2 * x₀.2.2 - d) / 8
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((2 : ℕ) : ℝ) * ε + cmEps d x₀) := by
    simp only [ε, cmEps]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 2 * Knear) 2 hc (fun η => (hb η).1)
    (fun η => (hb η).2) hε he₀ (by linarith) has
  obtain ⟨A, hA, hpd⟩ := hH0.abs_pd_centLin_le_unif hU
  obtain ⟨A₂, hA₂, hpd2⟩ := hH.abs_pd2_centLin_le_unif hU
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K Knear hF hU hUc hx₀ hLS
  obtain ⟨K1, hK1, hL1⟩ := hH0.exists_L_sub_le
  have hγ' := cgam_nonneg (fun j => (hF.order j).1)
  refine ⟨K' * ((A * A + A₂) * Real.exp K1 * Real.exp C₀), by positivity,
    fun h hh hh1 v hv hδ η hη a b ω => ?_⟩
  set y := cent x₀.2.2 h v
  have hy : y ∈ U := hv.1.1
  set δ := (jetOf v).2.2 - x₀.2.2
  have hδε : |δ| < cmEps d x₀ / 2 := hv.2
  have he : 0 ≤ 2 * |δ| := by positivity
  have hee : 2 * |δ| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |δ| * Real.log (1 / h) ≤ 2 * Knear := by linarith
  have hlog := hC₀ h hh hh1 v hv hδ
  have hk : ck a + ck b ≤ 2 := by have := ck_le_one a; have := ck_le_one b; omega
  have hG : ∀ ω', |centD2 (L η) x₀.2.2 h v a b ω'| ≤
      (A * A + A₂) * Real.exp K1 * GaussianLean.wEnv (cgam γ a + cgam γ b) ω' * lamH h ω' ^ (ck a + ck b) *
        Real.exp (L η0 y ω') := fun ω' => by
    unfold centD2
    have hLe : Real.exp (L η y ω') ≤ Real.exp K1 * Real.exp (L η0 y ω') := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hL1 η hη y hy ω')).2])
    have hl1 : 1 ≤ lamH h ω' ^ (ck a + ck b) := one_le_pow₀ (one_le_lamH h ω')
    have hW := GaussianLean.wEnv_nonneg (cgam γ a + cgam γ b) ω'
    have h1 := hpd h hh y hy η hη a ω'
    have h2 := hpd h hh y hy η hη b ω'
    have h3 := hpd2 h y hy η hη a b ω'
    have e1 : A * GaussianLean.wEnv (cgam γ a) ω' * lamH h ω' ^ ck a *
        (A * GaussianLean.wEnv (cgam γ b) ω' * lamH h ω' ^ ck b) =
        A * A * GaussianLean.wEnv (cgam γ a + cgam γ b) ω' * lamH h ω' ^ (ck a + ck b) := by
      rw [GaussianLean.wEnv_add, pow_add]; ring
    have hX : |pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω' *
          pd (L η) y (centLin h (EuclideanSpace.single b 1)) ω' +
          pd2 (L η) y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω'| ≤
        (A * A + A₂) * GaussianLean.wEnv (cgam γ a + cgam γ b) ω' * lamH h ω' ^ (ck a + ck b) := by
      calc _ ≤ |pd (L η) y (centLin h (EuclideanSpace.single a 1)) ω'| *
              |pd (L η) y (centLin h (EuclideanSpace.single b 1)) ω'| +
            |pd2 (L η) y (centLin h (EuclideanSpace.single b 1)) (centLin h (EuclideanSpace.single a 1)) ω'| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ A * GaussianLean.wEnv (cgam γ a) ω' * lamH h ω' ^ ck a *
            (A * GaussianLean.wEnv (cgam γ b) ω' * lamH h ω' ^ ck b) +
            A₂ * GaussianLean.wEnv (cgam γ a + cgam γ b) ω' * 1 := by
            rw [mul_one]; exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
        _ ≤ _ := by
            rw [e1]
            have := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hA₂ hW)
            nlinarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (L η y ω') * |_| ≤ (Real.exp K1 * Real.exp (L η0 y ω')) *
          ((A * A + A₂) * GaussianLean.wEnv (cgam γ a + cgam γ b) ω' * lamH h ω' ^ (ck a + ck b)) :=
          mul_le_mul hLe hX (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have := hR (ck a + ck b) hk h hh hh1 (2 * |δ|) he hee heK ((A * A + A₂) * Real.exp K1) (cgam γ a + cgam γ b) C₀
    (by positivity) (add_nonneg (hγ' a) (hγ' b)) (fun ω' => Real.exp (L η0 y ω')) (centD2 (L η) x₀.2.2 h v a b)
    (fun ω' => Real.exp_pos _) hlog hG ω
  rw [mEnv_add, pow_add, show mEnv h (cgam γ a) ω * mEnv h (cgam γ b) ω *
      (LambdaBar h (dualLattice h) ω ^ ck a * LambdaBar h (dualLattice h) ω ^ ck b) =
      (mEnv h (cgam γ a) ω * LambdaBar h (dualLattice h) ω ^ ck a) *
      (mEnv h (cgam γ b) ω * LambdaBar h (dualLattice h) ω ^ ck b) by ring, ← centEnv_eq, ← centEnv_eq] at this
  exact this

/-- **`lem:pc-symb`(b)–(c), second-order folded bound, uniformly in `η ∈ H`**: one `K` with
`|(∂_a∂_bF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_aM^h_b`, `f = f_{ϑ₀,η₀}`. -/
theorem centNuisFold_ratio2_le (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v ∈ cmTheta d x₀ U h,
      |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h) ≤ 1 → ∀ η ∈ H, ∀ (a b : Fin (p + 2)) (ω : Fin d → ℝ),
      |foldSum h (centD2 (L η) x₀.2.2 h v a b) ω / foldSum h (fun ω' => Real.exp (L η0 x₀ ω')) ω| ≤
        K * (centEnv γ h a ω * centEnv γ h b ω) := by
  apply centNuisFold_ratio2_le_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

end nuisSymb2

end MLEJets.Bridge
