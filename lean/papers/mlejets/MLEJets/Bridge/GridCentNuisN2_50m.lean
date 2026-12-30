import MLEJets.Bridge.GridCentNuisEtaDeriv50j

/-!
# Second-order (N) on the near set × `H`: `|∂²_η r| ≤ C m_{γ'}` (`lem:pc-nuis`(iii))

Paper: `supp/part3.tex`, thm:jointbeta (l.774): "`|∂²_η log f_{ϑ,η}| ≤ C w_{γ'}` on `Θ' × H'`" — an explicit
hypothesis of thm:jointbeta, Lean atom `P3Grid.AssH2`. It is encoded here as **`AssH2S`** (a derivative field
`d2ηL` of `η ↦ ∂_η L_η` on `U × H'` with `‖d2ηL‖ ≤ C₂ w_{γ'}`); nothing beyond the paper is assumed.

* **`AssH2S.hasFDerivAt_foldSum_eta2`**: termwise second `η`-derivative of the folded density,
  `∂_η ∑_q e^{L_η}∂_ηL_η = ∑_q e^{L_η}(∂²_ηL_η + ∂_ηL_η ⊗ ∂_ηL_η)`.
* **`AssH2S.norm_foldSum_eta2_deriv_le`**: its norm is `≤ (C₂ + C_N²)e^{C_N|η-η₀|}(w_{γ'}f_{y,η₀})_h`.
* **`cnLη`**: the `η`-derivative field of `r` for the centred nuisance representations (`centNuisRep`, any
  derivative fields, hence `cnRep`, `cnRepJ`), on the near set.
* **`centNuisRep_HN2on_near`**: (N), second order, `HN2on (wN γ')` with the field `cnLη`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MLEJets.Partials19b GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

/-- **thm:jointbeta's second-order nuisance hypothesis** (`supp/part3.tex` l.774, Lean atom `P3Grid.AssH2`):
`|∂²_η log f_{ϑ,η}| ≤ C₂ w_{γ'}` on `U × H'` (`U` in place of `Θ'`, as for Assumption H), with `d2ηL` the
derivative of the field `dηL` of `∂_η log f`. -/
structure AssH2S (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (U : Set (Jet p)) (H' : Set (P3Vec r)) (γ' C2 : ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ) : Prop where
  hasDeriv : ∀ x ∈ U, ∀ e ∈ H', ∀ ω, HasFDerivAt (fun e' => dηL e' x ω) (d2ηL e x ω) e
  C2_nonneg : 0 ≤ C2
  bd : ∀ x ∈ U, ∀ e ∈ H', ∀ ω, ‖d2ηL e x ω‖ ≤ C2 * Partials19b.wEnv γ' ω

section eta2

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

/-- The termwise second derivative. -/
noncomputable def eta2Term (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ)
    (e : P3Vec r) (y : Jet p) (ξ : Fin d → ℝ) : P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ :=
  Real.exp (L e y ξ) • d2ηL e y ξ + (Real.exp (L e y ξ) • dηL e y ξ).smulRight (dηL e y ξ)

lemma eta2Term_hasFDerivAt (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    {y : Jet p} (hy : y ∈ U) {e : P3Vec r} (he : e ∈ H') (ξ : Fin d → ℝ) :
    HasFDerivAt (fun e' => Real.exp (L e' y ξ) • dηL e' y ξ) (eta2Term L dηL d2ηL e y ξ) e :=
  (hH.hasDeriv_L y hy e he ξ).exp.smul (h2.hasDeriv y hy e he ξ)

lemma eta2Term_norm_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    {y : Jet p} (hy : y ∈ U) {e : P3Vec r} (he : e ∈ H') (ξ : Fin d → ℝ) :
    ‖eta2Term L dηL d2ηL e y ξ‖ ≤
      (C2 + CN ^ 2) * Real.exp (CN * ‖e - η0‖) * (GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) := by
  have hCN := hH.CN_nonneg
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hw0 : 0 ≤ GaussianLean.wEnv γ' ξ := GaussianLean.wEnv_nonneg _ _
  have hw1 : GaussianLean.wEnv γ' ξ ≤ 1 := GaussianLean.wEnv_le_one hγ _
  have hA : ‖dηL e y ξ‖ ≤ CN * GaussianLean.wEnv γ' ξ :=
    (hH.bd_L y hy e he ξ).trans (mul_le_mul_of_nonneg_left (wEnvE_le_wEnv hγ _) hCN)
  have hB : ‖d2ηL e y ξ‖ ≤ C2 * GaussianLean.wEnv γ' ξ := by
    exact (h2.bd y hy e he ξ).trans (mul_le_mul_of_nonneg_left (wEnvE_le_wEnv hγ _) h2.C2_nonneg)
  have hx := hH.exp_L_le hy he ξ
  set X := Real.exp (L e y ξ)
  have hX : 0 < X := Real.exp_pos _
  unfold eta2Term
  calc ‖X • d2ηL e y ξ + (X • dηL e y ξ).smulRight (dηL e y ξ)‖
      ≤ ‖X • d2ηL e y ξ‖ + ‖(X • dηL e y ξ).smulRight (dηL e y ξ)‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ X * ‖d2ηL e y ξ‖ + X * ‖dηL e y ξ‖ * ‖dηL e y ξ‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        have a1 : ‖X • d2ηL e y ξ‖ ≤ ‖X‖ * ‖d2ηL e y ξ‖ := ContinuousLinearMap.opNorm_smul_le X (d2ηL e y ξ)
        have a2 : ‖X • dηL e y ξ‖ ≤ ‖X‖ * ‖dηL e y ξ‖ := ContinuousLinearMap.opNorm_smul_le X (dηL e y ξ)
        rw [Real.norm_eq_abs, abs_of_pos hX] at a1 a2
        have := mul_le_mul_of_nonneg_right a2 (norm_nonneg (dηL e y ξ))
        linarith
    _ ≤ X * (C2 * GaussianLean.wEnv γ' ξ) + X * (CN * GaussianLean.wEnv γ' ξ) * (CN * GaussianLean.wEnv γ' ξ) := by
        have b1 := mul_le_mul_of_nonneg_left hB hX.le
        have b2 := mul_le_mul hA hA (norm_nonneg _) (by positivity)
        have b3 := mul_le_mul_of_nonneg_left b2 hX.le
        nlinarith
    _ ≤ X * ((C2 + CN ^ 2) * GaussianLean.wEnv γ' ξ) := by
        have : CN * GaussianLean.wEnv γ' ξ * (CN * GaussianLean.wEnv γ' ξ) ≤ CN ^ 2 * GaussianLean.wEnv γ' ξ := by
          have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg (sq_nonneg CN) hw0)
          nlinarith
        nlinarith
    _ ≤ _ := by
        have hc : 0 ≤ (C2 + CN ^ 2) * GaussianLean.wEnv γ' ξ :=
          mul_nonneg (add_nonneg h2.C2_nonneg (sq_nonneg _)) hw0
        calc X * ((C2 + CN ^ 2) * GaussianLean.wEnv γ' ξ)
            ≤ (Real.exp (CN * ‖e - η0‖) * Real.exp (L η0 y ξ)) * ((C2 + CN ^ 2) * GaussianLean.wEnv γ' ξ) :=
              mul_le_mul_of_nonneg_right hx hc
          _ = _ := by ring

/-- **Termwise second `η`-derivative of the folded density** at `η ∈ H'`. -/
theorem AssH2S.hasFDerivAt_foldSum_eta2 (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) {y : Jet p} (hy : y ∈ U)
    {η : P3Vec r} (hη : η ∈ H') (hb : ℝ) (ω : Fin d → ℝ)
    (hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / hb) • intVec q))) :
    HasFDerivAt (fun e => ∑' q : Fin d → ℤ, Real.exp (L e y (ω + (2 * π / hb) • intVec q)) •
        dηL e y (ω + (2 * π / hb) • intVec q))
      (∑' q : Fin d → ℤ, eta2Term L dηL d2ηL η y (ω + (2 * π / hb) • intVec q)) η := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hH.isOpen η hη
  have hCN := hH.CN_nonneg
  have hC := add_nonneg h2.C2_nonneg (sq_nonneg CN)
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set ξ : (Fin d → ℤ) → Fin d → ℝ := fun q => ω + (2 * π / hb) • intVec q
  have hf : ∀ (q : Fin d → ℤ) (e : P3Vec r), e ∈ Metric.ball η δ →
      HasFDerivAt (fun e' => Real.exp (L e' y (ξ q)) • dηL e' y (ξ q)) (eta2Term L dηL d2ηL e y (ξ q)) e :=
    fun q e he => eta2Term_hasFDerivAt hH h2 hy (hball he) _
  have hf' : ∀ (q : Fin d → ℤ) (e : P3Vec r), e ∈ Metric.ball η δ →
      ‖eta2Term L dηL d2ηL e y (ξ q)‖ ≤
        (C2 + CN ^ 2) * Real.exp (CN * (‖η - η0‖ + δ)) * Real.exp (L η0 y (ξ q)) := by
    intro q e he
    have he' := hball he
    have hde : ‖e - η0‖ ≤ ‖η - η0‖ + δ := by
      have : ‖e - η‖ < δ := by rw [← dist_eq_norm]; exact he
      calc ‖e - η0‖ = ‖(e - η) + (η - η0)‖ := by congr 1; abel
        _ ≤ ‖e - η‖ + ‖η - η0‖ := norm_add_le _ _
        _ ≤ ‖η - η0‖ + δ := by linarith
    have h1 := eta2Term_norm_le hH h2 hy he' (ξ q)
    have h3 : Real.exp (CN * ‖e - η0‖) ≤ Real.exp (CN * (‖η - η0‖ + δ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hde hCN)
    have hw0 := GaussianLean.wEnv_nonneg γ' (ξ q)
    have hw1 := GaussianLean.wEnv_le_one hγ (ξ q)
    have hE0 := (Real.exp_pos (L η0 y (ξ q))).le
    refine h1.trans ?_
    calc (C2 + CN ^ 2) * Real.exp (CN * ‖e - η0‖) * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q)))
        ≤ (C2 + CN ^ 2) * Real.exp (CN * (‖η - η0‖ + δ)) * (1 * Real.exp (L η0 y (ξ q))) := by
          gcongr
      _ = _ := by ring
  have hf0 : Summable fun q : Fin d → ℤ => Real.exp (L η y (ξ q)) • dηL η y (ξ q) := by
    refine Summable.of_norm_bounded (hs.mul_left (CN * Real.exp (CN * ‖η - η0‖))) (fun q => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hH.exp_L_le hy hη (ξ q)
    have h2' : ‖dηL η y (ξ q)‖ ≤ CN := (hH.bd_L y hy η hη _).trans
      (mul_le_of_le_one_right hCN (Partials19b.wEnv_le_one hγ _))
    calc Real.exp (L η y (ξ q)) * ‖dηL η y (ξ q)‖
        ≤ (Real.exp (CN * ‖η - η0‖) * Real.exp (L η0 y (ξ q))) * CN :=
          mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact hasFDerivAt_tsum_of_isPreconnected
    (f := fun (q : Fin d → ℤ) (e : P3Vec r) => Real.exp (L e y (ξ q)) • dηL e y (ξ q))
    (f' := fun (q : Fin d → ℤ) (e : P3Vec r) => eta2Term L dηL d2ηL e y (ξ q))
    (u := fun q => (C2 + CN ^ 2) * Real.exp (CN * (‖η - η0‖ + δ)) * Real.exp (L η0 y (ξ q)))
    (hs.mul_left _) Metric.isOpen_ball (convex_ball η δ).isPreconnected hf hf' (Metric.mem_ball_self hδ) hf0
    (Metric.mem_ball_self hδ)

/-- **Bound on the second `η`-derivative of the folded density**:
`‖∂²_η(f_{y,η})_h(ω)‖ ≤ (C₂ + C_N²)e^{C_N|η-η₀|}(w_{γ'}f_{y,η₀})_h(ω)`. -/
theorem AssH2S.norm_foldSum_eta2_deriv_le (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) {y : Jet p} (hy : y ∈ U)
    {η : P3Vec r} (hη : η ∈ H') (hb : ℝ) (ω : Fin d → ℝ)
    (hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / hb) • intVec q))) :
    ‖∑' q : Fin d → ℤ, eta2Term L dηL d2ηL η y (ω + (2 * π / hb) • intVec q)‖ ≤
      (C2 + CN ^ 2) * Real.exp (CN * ‖η - η0‖) *
        foldSum hb (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω := by
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  set ξ : (Fin d → ℤ) → Fin d → ℝ := fun q => ω + (2 * π / hb) • intVec q
  set K := (C2 + CN ^ 2) * Real.exp (CN * ‖η - η0‖)
  have hbd : ∀ q, ‖eta2Term L dηL d2ηL η y (ξ q)‖ ≤
      K * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q))) := fun q =>
    eta2Term_norm_le hH h2 hy hη (ξ q)
  have hws : Summable fun q => GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q)) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le)
      (fun q => mul_le_of_le_one_left (Real.exp_pos _).le (GaussianLean.wEnv_le_one hγ _)) hs
  have hsum : Summable fun q => K * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q))) := hws.mul_left K
  unfold foldSum
  calc ‖∑' q, eta2Term L dηL d2ηL η y (ξ q)‖
      ≤ ∑' q, K * (GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q))) :=
        tsum_of_norm_bounded (E := P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ) hsum.hasSum hbd
    _ = K * ∑' q, GaussianLean.wEnv γ' (ξ q) * Real.exp (L η0 y (ξ q)) := tsum_mul_left

end eta2

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- **Second-order bound of (N) on `𝒰ₙ × H`, `L²` form** (as `FinRep.HN2on`, pointwise in `x`): for the field
`Lη n u η x = ∂_η r_{u,η}(x)`, `e ↦ Lη n u e x` has a derivative `L2` within `H` at every `η ∈ H` with
`‖L2‖ ≤ C w(ρ(x))` (`|∂²_η r| ≤ C w'`). -/
def HN2on (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ) : Prop :=
  ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ∃ L2 : N →L[ℝ] N →L[ℝ] ℝ,
    HasFDerivWithinAt (fun e => Lη n u e x) L2 H η ∧ ‖L2‖ ≤ Cn * w (R.ρ n x)

end L2Rep

section nuisN2

open MeasureTheory GaussianLean.L2Compression

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The `η`-derivative field of `r`** for the centred nuisance representations:
`Lη n u η x = (f_{0,h}(ω))⁻¹ ∑_q e^{L_η(y_u,ω_q)}∂_ηL_η(y_u,ω_q)`, `y_u` the centred jet of `ϑ₀ + Δₙu` (read in
`Θ'ₙ`). On the near set × `H` it is the derivative of `η ↦ r_{u,η}(x)` (`centNuisRep_HN1on_near`). -/
noncomputable def cnLη : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → P3Vec r →L[ℝ] ℝ := fun n u η x =>
  (foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) (WithLp.ofLp x.1))⁻¹ •
    ∑' q : Fin d → ℤ,
      Real.exp (L η (cent x₀.2.2 (h n)
          ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n (WithLp.toLp 2 u)))
          (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)) •
        dηL η (cent x₀.2.2 (h n)
          ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).ptS n (WithLp.toLp 2 u)))
          (WithLp.ofLp x.1 + (2 * π / h n) • intVec q)

open Matrix GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **Second-order bound of (N) on the near set × `H`** (`lem:pc-nuis`(iii), `L²` form `HN2on`) for the joint
representation `centNuisRep` (any derivative fields and envelopes, radius `dist(ω,Λ_h^*)`), with `w' = wN γ'` and
the field `cnLη`: `‖∂²_η r_{u,η}(x)‖ ≤ C_n m_{γ'}(ω)`. Inputs: Assumption H(i), Assumptions E–F at `η₀`, and
thm:jointbeta's hypothesis `|∂²_η log f| ≤ C w_{γ'}` (`AssH2S`). -/
theorem centNuisRep_HN2on_near_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).HN2on (wN γ')
      (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}) H
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) := by
  have hη0 := hH.η0_mem
  have hE := hH.E η0 hη0
  have hF := hH.F η0 hη0
  have hLS := hH.logScale η0 hη0
  have hCN := hH.CN_nonneg
  have hC := add_nonneg h2.C2_nonneg (sq_nonneg CN)
  have hγ : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  obtain ⟨D0, hD⟩ := hH.H_compact.isBounded.subset_closedBall η0
  have hDη : ∀ η ∈ H, ‖η - η0‖ ≤ D0 := fun η hη => by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hD hη)
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set ε := (2 * x₀.2.2 - d) / 8
  have hε : 0 < ε := by simp only [ε]; linarith
  have he₀ : 0 ≤ cmEps d x₀ := by unfold cmEps; linarith
  have has : (d : ℝ) < 2 * x₀.2.2 - (((2 : ℕ) : ℝ) * ε + cmEps d x₀) := by
    simp only [ε, cmEps]; push_cast; linarith
  obtain ⟨K', hK', hR⟩ := foldRatio_bound (s := 2 * x₀.2.2) (K := 2 * Knear) 2 hc (fun η => (hb η).1)
    (fun η => (hb η).2) hε he₀ (by linarith) has
  obtain ⟨C₀, hC₀⟩ := abs_log_centRatio_le_K Knear hF hU hUc hx₀ hLS
  set Cn := (C2 + CN ^ 2) * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀))
  refine ⟨Cn, Eventually.of_forall fun n u hu η hη x => ?_⟩
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.ptS n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ cmTheta d x₀ U (h n) := S0.ptS_mem n _
  have hy : y ∈ U := hv.1.1
  have hvpt : v = S0.pt n (WithLp.toLp 2 u) := by simp only [v, P3FoldModelN.ptS]; exact ite_eq_left hu.1
  have hδ : |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ Knear := by
    have e : (jetOf (S0.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2 =
        Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) :=
      centModel_beta_sub (hH.E _ (cnH_mem hη0 η0)) (hH.F _ (cnH_mem hη0 η0)) hU hUc hx₀
        (hH.logScale _ (cnH_mem hη0 η0)) N η0 Δ noise h m hΔ hh hh1 hm n u
    rw [hvpt, e]; exact hu.2
  have hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / h n) • intVec q)) := by
    refine summable_fold_of_le (C := S0.B n) (hh n) (S0.s_gt n) (fun ξ => (Real.exp_pos _).le) (fun ξ => ?_) ω
    have := S0.hi n v hv ξ
    have e : S0.fθ n v ξ = Real.exp (L η0 y ξ) := by
      show Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) v) ξ) = _
      rw [cnH_of_mem hη0]
    rwa [e] at this
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  have hZ : 0 < Z := by
    have hs0 : Summable fun q : Fin d → ℤ => Real.exp (L η0 x₀ (ω + (2 * π / h n) • intVec q)) :=
      summable_fold_of_le (C := C) (hh n) (by linarith) (fun ξ => (Real.exp_pos _).le)
        (fun ξ => (hb ξ).2) ω
    exact hs0.tsum_pos (fun q => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  set D2 := ∑' q : Fin d → ℤ, eta2Term L dηL d2ηL η y (ω + (2 * π / h n) • intVec q)
  refine ⟨Z⁻¹ • D2, ?_, ?_⟩
  · exact ((h2.hasFDerivAt_foldSum_eta2 hH hy (hH.H_sub hη) (h n) ω hs).const_smul Z⁻¹).hasFDerivWithinAt
  · have h1 := h2.norm_foldSum_eta2_deriv_le hH hy (hH.H_sub hη) (h n) ω hs
    have hlog := hC₀ (h n) (hh n) (hh1 n) v hv hδ
    have hδε : |(jetOf v).2.2 - x₀.2.2| < cmEps d x₀ / 2 := hv.2
    have he : 0 ≤ 2 * |(jetOf v).2.2 - x₀.2.2| := by positivity
    have hee : 2 * |(jetOf v).2.2 - x₀.2.2| ≤ cmEps d x₀ := by linarith
    have heK : 2 * |(jetOf v).2.2 - x₀.2.2| * Real.log (1 / h n) ≤ 2 * Knear := by linarith
    have h2r := hR 0 (by norm_num) (h n) (hh n) (hh1 n) _ he hee heK 1 γ' C₀ zero_le_one hγ
      (fun ξ => Real.exp (L η0 y ξ)) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ))
      (fun ξ => Real.exp_pos _) hlog (fun ξ => by
        rw [abs_of_nonneg (mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le), pow_zero, mul_one,
          one_mul]) ω
    rw [pow_zero, mul_one] at h2r
    have hF0 : 0 ≤ foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω :=
      tsum_nonneg fun q => mul_nonneg (GaussianLean.wEnv_nonneg _ _) (Real.exp_pos _).le
    rw [abs_of_nonneg (div_nonneg hF0 hZ.le)] at h2r
    have hρ : wN γ' (l2RhoD h n x) = mEnv (h n) γ' ω := wN_l2RhoD γ' h n x
    show ‖Z⁻¹ • D2‖ ≤ Cn * wN γ' (l2RhoD h n x)
    rw [hρ]
    have hsm : ‖Z⁻¹ • D2‖ ≤ ‖Z⁻¹‖ * ‖D2‖ := ContinuousLinearMap.opNorm_smul_le Z⁻¹ D2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hZ)] at hsm
    refine hsm.trans ?_
    have h3 : Real.exp (CN * ‖η - η0‖) ≤ Real.exp (CN * D0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hDη η hη) hCN)
    have hA : 0 ≤ (C2 + CN ^ 2) * Real.exp (CN * D0) := by positivity
    calc Z⁻¹ * ‖D2‖ ≤ Z⁻¹ * ((C2 + CN ^ 2) * Real.exp (CN * ‖η - η0‖) *
          foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hZ).le
      _ ≤ Z⁻¹ * ((C2 + CN ^ 2) * Real.exp (CN * D0) *
          foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω) := by gcongr
      _ = (C2 + CN ^ 2) * Real.exp (CN * D0) *
          (foldSum (h n) (fun ξ => GaussianLean.wEnv γ' ξ * Real.exp (L η0 y ξ)) ω / Z) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (C2 + CN ^ 2) * Real.exp (CN * D0) * (K' * (1 * Real.exp C₀) * mEnv (h n) γ' ω) :=
          mul_le_mul_of_nonneg_left h2r hA
      _ = Cn * mEnv (h n) γ' ω := by simp only [Cn]; ring

/-- **Second-order bound of (N) on the near set × `H`** (`lem:pc-nuis`(iii), `L²` form `HN2on`) for the joint
representation `centNuisRep` (any derivative fields and envelopes, radius `dist(ω,Λ_h^*)`), with `w' = wN γ'` and
the field `cnLη`: `‖∂²_η r_{u,η}(x)‖ ≤ C_n m_{γ'}(ω)`. Inputs: Assumption H(i), Assumptions E–F at `η₀`, and
thm:jointbeta's hypothesis `|∂²_η log f| ≤ C w_{γ'}` (`AssH2S`). -/
theorem centNuisRep_HN2on_near (h2 : AssH2S L U H' γ' C2 dηL d2ηL)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).HN2on (wN γ')
      (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) H
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) :=
  centNuisRep_HN2on_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm 1 zero_le_one h2

/-- **`cnLη` is the `η`-derivative of `r`** on the near set × `H` (the first clause of `HNmixOn`), for
`centNuisRep` with any derivative fields (hence `cnRep`, `cnRepJ`). Assumption H(i) and E–F at `η₀` only. -/
theorem centNuisRep_cnLη_hasFDerivWithinAt
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} (n : ℕ) (u : Fin (p + 2) → ℝ)
    (hu : (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n)
    {η : P3Vec r} (hη : η ∈ H) (x : E × Fin 2) :
    HasFDerivWithinAt
      (fun e => (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ (l2RhoD h)).r n u e x)
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η x) H η := by
  have hη0 := hH.η0_mem
  have hE := hH.E η0 hη0
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hdec := hE.decay
  set S0 := centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0
  set v := S0.ptS n (WithLp.toLp 2 u)
  set y := cent x₀.2.2 (h n) v
  set ω := WithLp.ofLp x.1
  have hv : v ∈ cmTheta d x₀ U (h n) := S0.ptS_mem n _
  have hy : y ∈ U := hv.1.1
  have hs : Summable fun q : Fin d → ℤ => Real.exp (L η0 y (ω + (2 * π / h n) • intVec q)) := by
    refine summable_fold_of_le (C := S0.B n) (hh n) (S0.s_gt n) (fun ξ => (Real.exp_pos _).le) (fun ξ => ?_) ω
    have := S0.hi n v hv ξ
    have e : S0.fθ n v ξ = Real.exp (L η0 y ξ) := by
      show Real.exp (L (cnH H η0 η0) (cent x₀.2.2 (h n) v) ξ) = _
      rw [cnH_of_mem hη0]
    rwa [e] at this
  set Z := foldSum (h n) (fun ξ => Real.exp (L η0 x₀ ξ)) ω
  have hg := ((hH.hasFDerivAt_foldSum_eta hy (hH.H_sub hη) (h n) ω hs).mul_const Z⁻¹).sub_const 1
  refine hg.hasFDerivWithinAt.congr (fun e he => ?_) ?_
  · show (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n (WithLp.toLp 2 u) e x.1 /
      S0.toFoldCov.F n 0 η0 x.1 - 1 = _
    rw [centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he,
      show S0.toFoldCov.F n 0 η0 x.1 = cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eq,
      div_eq_mul_inv]
    rfl
  · show (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n (WithLp.toLp 2 u) η x.1 /
      S0.toFoldCov.F n 0 η0 x.1 - 1 = _
    rw [centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη,
      show S0.toFoldCov.F n 0 η0 x.1 = cnF0 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n x.1 from rfl, cnF0_eq,
      div_eq_mul_inv]
    rfl

end nuisN2

end MLEJets.Bridge
