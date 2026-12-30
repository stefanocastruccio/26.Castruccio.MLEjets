import MLEJets.Bridge.GridCentNuisSymb_K51d
import MLEJets.Bridge.P3CentModelURatio

/-!
# G1' groundwork: the uniform-in-`η` folded symbol bounds on the near set of `A_h⁻¹U`

`centNuisFold_ratio_le_K`, `centNuisFold_ratio2_le_K` (51d) are stated on the clipping domain `cmTheta`
(`A_h⁻¹(U ∩ B(ϑ₀,1)) ∩ {|β-β₀| < ε₀/2}`): the distance bound enters only through the log-ratio bound
`abs_log_centRatio_le_K` at `η₀`. With K(i) at `η₀` on `U` (`centAssKi`, the two-sided bounds
`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}` uniform on `U`) the log-ratio bound holds on all of `A_h⁻¹U`, hence:

* **`centNuisFold_ratio_le_KU`**: `|(∂_aF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_a` for `A_hϑ^c ∈ U`, `|β-β₀| < ε₀/2`,
  `|β-β₀|log(1/h) ≤ K₀`, uniformly in `η ∈ H` (`f = f_{ϑ₀,η₀}`);
* **`centNuisFold_ratio2_le_KU`**: the second-order bound `|(∂_a∂_bF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_aM^h_b`, same range.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section kAU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

/-- **`lem:pc-symb`(c), first-order folded bound, uniformly in `η ∈ H`, on the near set of `A_h⁻¹U`** (no distance clipping; K(i) at `η₀`, `centAssKi`): one `K` with
`|(∂_aF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_a` for `0 < h ≤ 1`, `ϑ^c` in the near set, `η ∈ H`, all `ω`; `f = f_{ϑ₀,η₀}`. -/
theorem centNuisFold_ratio_le_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hK0 : centAssKi (L η0) U γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v : P3Vec (p + 2), cent x₀.2.2 h v ∈ U →
      |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 →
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
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U Knear hK0 hx₀
  obtain ⟨K1, hK1, hL1⟩ := hH.exists_L_sub_le
  have hγ' := cgam_nonneg (fun j => (hF.order j).1)
  refine ⟨K' * (A * Real.exp K1 * Real.exp C₀), by positivity, fun h hh hh1 v hvU hvβ hδ η hη a ω => ?_⟩
  set y := cent x₀.2.2 h v
  have hy : y ∈ U := hvU
  set δ := (jetOf v).2.2 - x₀.2.2
  have hδε : |δ| < cmEps d x₀ / 2 := hvβ
  have he : 0 ≤ 2 * |δ| := by positivity
  have hee : 2 * |δ| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |δ| * Real.log (1 / h) ≤ 2 * Knear := by linarith
  have hlog := hC₀ h hh hh1 v hvU (by linarith) hδ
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

/-- **`lem:pc-symb`(b)–(c), second-order folded bound, uniformly in `η ∈ H`, on the near set of `A_h⁻¹U`** (no distance clipping): one `K` with
`|(∂_a∂_bF^c_{ϑ^c,η})_h/f_h| ≤ KM^h_aM^h_b`, `f = f_{ϑ₀,η₀}`. -/
theorem centNuisFold_ratio2_le_KU (Knear : ℝ) (hKnear : 0 ≤ Knear) (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hK0 : centAssKi (L η0) U γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ v : P3Vec (p + 2), cent x₀.2.2 h v ∈ U →
      |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 →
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
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_U Knear hK0 hx₀
  obtain ⟨K1, hK1, hL1⟩ := hH0.exists_L_sub_le
  have hγ' := cgam_nonneg (fun j => (hF.order j).1)
  refine ⟨K' * ((A * A + A₂) * Real.exp K1 * Real.exp C₀), by positivity,
    fun h hh hh1 v hvU hvβ hδ η hη a b ω => ?_⟩
  set y := cent x₀.2.2 h v
  have hy : y ∈ U := hvU
  set δ := (jetOf v).2.2 - x₀.2.2
  have hδε : |δ| < cmEps d x₀ / 2 := hvβ
  have he : 0 ≤ 2 * |δ| := by positivity
  have hee : 2 * |δ| ≤ cmEps d x₀ := by linarith
  have heK : 2 * |δ| * Real.log (1 / h) ≤ 2 * Knear := by linarith
  have hlog := hC₀ h hh hh1 v hvU (by linarith) hδ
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

end kAU

end MLEJets.Bridge
