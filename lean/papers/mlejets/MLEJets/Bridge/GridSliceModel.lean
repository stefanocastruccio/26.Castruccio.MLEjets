import MLEJets.Bridge.GridSliceA
import MLEJets.Bridge.P3FoldModelABH
import MLEJets.Bridge.P3InfoS
import MLEJets.AssFGrad
import MLEJets.Bridge.P3CentC2Cont
import MLEJets.Bridge.P3CentD2Bound

/-!
# The `β = β₀` slice of an unknown-smoothness model is a known-smoothness model (`P3FoldModelABH`), with C from G

Paper `supp/part3.tex`, `ass:H`(ii): "for every `η ∈ H`, the model `ϑ ↦ f_{ϑ,η}` satisfies Assumptions A–B
(smoothness known) or Assumptions E–F (smoothness unknown), with constants that do not depend on `η`; and at `η₀` it
also satisfies Assumption C, resp. G, with norming `Δ_h = Δ_h(η₀)` and limit `Γ`."

* **`AssHSU`**: `AssHS` together with the paper's uniform-constant clause for Assumption F(ii) and F(iii) (one
  constant for all `η ∈ H`). `AssHS` alone lets the constants of E–F depend on `η` (weaker than the paper). The E
  and F(i) constants are uniform already under `AssHS` (`slice_assA_unif`, `slice_assF1_unif`, `GridSliceA.lean`).
* **`sliceModel`**: the `β = β₀` slice as a `P3FoldModelABH (p+1) r d`: coordinates `(τ, θ)`,
  `U_s = {(τ,θ) : (τ,θ,β₀) ∈ U ∩ B(ϑ₀,1)}`, `f_{(τ,θ),η} = exp L_η(τ,θ,β₀)`, `d_af = f ∂_aL`,
  `d_{ab}f = f(∂_b∂_aL + ∂_aL∂_bL)`, orders `γ_τ = 0`, `γ_{θ_j} = γ_j`, `s = 2β₀`. Assumptions A–B on `U_s × H` with
  constants uniform over `H`, (B1) and measurability are proved.
* **`slice_assC_of_G`**: Assumption C for the slice from Assumption G at `η₀`: the growth bound is that of G on the
  `(τ,θ)` coordinates, the normed Whittle information of the slice is the `(τ,θ)` principal block of the centred one,
  and its limit is the `(τ,θ)` principal block of `Γ` (positive definite).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set Metric MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

local notation "wE" => MLEJets.Partials19b.wEnv

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

/-! ## The uniform-constant clause of `ass:H`(ii) -/

/-- **`ass:H` for the unknown-smoothness model, with the paper's uniform-constant clause** ("Assumptions E–F … with
constants that do not depend on `η`"): `AssHS`, and one constant for Assumption F(ii) and one for F(iii) valid for
every `η ∈ H`. (The constants of Assumption E and F(i) are then uniform too: `slice_assA_unif`,
`slice_assF1_unif`.) -/
structure AssHSU (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (U : Set (Jet p)) (γ : Fin p → ℝ)
    (H H' : Set (P3Vec r)) (η0 : P3Vec r) (γ' CN : ℝ)
    (dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ)
    (dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ) : Prop
    extends AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd where
  /-- F(ii), one constant for all `η ∈ H` -/
  second_unif : ∃ C : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω,
    (∀ j k, |pd2 (L e) x (eTh j) (eTh k) ω| ≤ C * (wE (γ j) ω * wE (γ k) ω)) ∧
    (∀ j, |pd2 (L e) x (eTh j) eBe ω| ≤ C * wE (γ j) ω ∧ |pd2 (L e) x eBe (eTh j) ω| ≤ C * wE (γ j) ω) ∧
    |pd2 (L e) x eBe eBe ω| ≤ C
  /-- F(iii) gradient bounds, one constant for all `η ∈ H` -/
  grad_unif : ∃ C : ℝ, ∀ e ∈ H, ∀ ω, gradNorm (L e x₀) ω ≤ C * wE 1 ω ∧
    (∀ j, gradNorm (pd (L e) x₀ (eTh j)) ω ≤ C * (wE (γ j) ω * wE 1 ω)) ∧
    gradNorm (fun ω => pd (L e) x₀ eBe ω + Real.log (1 + nsq ω)) ω ≤ C * wE 1 ω

/-! ## Slice coordinates -/

/-- `(τ, θ) ↦ (τ, θ, β₀)`. -/
def slJet (β₀ : ℝ) (v : P3Vec (p + 1)) : Jet p := (v 0, fun j => v (Fin.succ j), β₀)

/-- The slice directions: `0 ↦ e_τ`, `j+1 ↦ e_{θ_j}`. -/
def slDir (a : Fin (p + 1)) : Jet p := Fin.cases eTau (fun j => eTh j) a

/-- `(τ, θ, β) ↦ (τ, θ)`. -/
noncomputable def slOf (x : Jet p) : P3Vec (p + 1) := WithLp.toLp 2 (Fin.cons x.1 x.2.1)

/-- Orders of the slice: `γ_τ = 0`, `γ_{θ_j} = γ_j`. -/
def slγ (γ : Fin p → ℝ) : Fin (p + 1) → ℝ := Fin.cases 0 γ

@[simp] lemma slJet_slOf (x : Jet p) : slJet x.2.2 (slOf x) = x := by
  obtain ⟨a, b, c⟩ := x; simp [slJet, slOf]

@[simp] lemma slJet_snd_snd (β₀ : ℝ) (v : P3Vec (p + 1)) : (slJet β₀ v).2.2 = β₀ := rfl

lemma slJet_add_single (β₀ : ℝ) (v : P3Vec (p + 1)) (a : Fin (p + 1)) (t : ℝ) :
    slJet β₀ (v + t • EuclideanSpace.single a (1 : ℝ)) = slJet β₀ v + t • slDir a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [slJet, slDir, Fin.cases_zero, eTau]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext i; simp [PiLp.single_apply, (Fin.succ_ne_zero i)]
    · simp
  · simp only [slJet, slDir, Fin.cases_succ, eTh]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [PiLp.single_apply, (Fin.succ_ne_zero j).symm]
    · ext i; simp [PiLp.single_apply, Pi.single_apply, Fin.succ_inj]
    · simp

lemma continuous_slJet (β₀ : ℝ) : Continuous (slJet (p := p) β₀) := by
  unfold slJet; fun_prop

lemma slγ_nonneg {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (a : Fin (p + 1)) : 0 ≤ slγ γ a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [slγ]
  · simpa [slγ] using hγ j

/-- The centred direction of a `(τ,θ)` coordinate is the slice direction. -/
lemma centLin_castSucc (h : ℝ) (a : Fin (p + 1)) :
    centLin h (EuclideanSpace.single (Fin.castSucc a) (1 : ℝ)) = slDir a := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [centLin, jetOf, slDir, Fin.cases_zero, eTau]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [PiLp.single_apply, Fin.succ_ne_zero]
    · ext i; simp [PiLp.single_apply, Fin.succ_ne_zero]
    · simp [PiLp.single_apply, Fin.succ_ne_zero]
  · simp only [centLin, jetOf, slDir, Fin.cases_succ, eTh]
    have h1 : (Fin.castSucc (Fin.succ j) : Fin (p + 2)) = Fin.succ (Fin.castSucc j) := rfl
    have h2 : Fin.succ (Fin.last p) ≠ Fin.succ (Fin.castSucc j) := by
      rw [Ne, Fin.succ_inj]; exact (Fin.castSucc_lt_last j).ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [PiLp.single_apply, h1, h2, (Fin.succ_ne_zero (Fin.castSucc j)).symm]
    · ext i; simp [PiLp.single_apply, Pi.single_apply, h1, Fin.succ_inj, Fin.castSucc_inj]
    · simp [PiLp.single_apply, h1, h2]

lemma centEnv_castSucc (γ : Fin p → ℝ) (h : ℝ) (a : Fin (p + 1)) (ω : Fin d → ℝ) :
    centEnv γ h (Fin.castSucc a) ω = GaussianLean.mEnv h (slγ γ a) ω := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [slγ, GaussianLean.mEnv]
  · have h1 : (Fin.castSucc (Fin.succ j) : Fin (p + 2)) = Fin.succ (Fin.castSucc j) := rfl
    rw [h1, centEnv_theta]; rfl

/-! ## Measurability of partial derivatives -/

/-- **Measurability of `ω ↦ ∂_vL(x,ω)`** at a point of an open set where `L(y,·)` is measurable and `L(·,ω)` is
differentiable at `x` (difference quotients along `t_n → 0`). -/
lemma measurable_pd_of_open {L : Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} (hU : IsOpen U) {x : Jet p}
    (hx : x ∈ U) (hm : ∀ y ∈ U, Measurable (L y)) (hd : ∀ ω, DifferentiableAt ℝ (fun y => L y ω) x)
    (v : Jet p) : Measurable (pd L x v) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set t : ℕ → ℝ := fun n => ε / ((‖v‖ + 1) * ((n : ℝ) + 2))
  have ht0 : ∀ n, 0 < t n := fun n => by simp only [t]; positivity
  have hmem : ∀ n, x + t n • v ∈ U := fun n => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 n)]
    have hv := norm_nonneg v
    have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hle : t n ≤ ε / (‖v‖ + 1) := by
      simp only [t]
      exact div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith)
    calc t n * ‖v‖ ≤ ε / (‖v‖ + 1) * ‖v‖ := mul_le_mul_of_nonneg_right hle hv
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have htt : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht0 n).ne'⟩
    have h1 : Tendsto (fun n : ℕ => (‖v‖ + 1) * ((n : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    exact h1.const_div_atTop ε
  refine measurable_of_tendsto_metrizable (f := fun n ω => slope (fun s : ℝ => L (x + s • v) ω) 0 (t n))
    (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · simp only [slope_def_field, sub_zero, zero_smul, add_zero]
    exact ((hm _ (hmem n)).sub (hm x hx)).div_const _
  · have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hD := (hd ω).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hpd : pd L x v ω = fderiv ℝ (fun y => L y ω) x v := pd_eq_fderiv (hd ω) v
    rw [hpd]
    exact (hasDerivAt_iff_tendsto_slope.1 hD).comp htt

/-! ## The slice model -/

/-- `U_s = {(τ,θ) : (τ,θ,β₀) ∈ U ∩ B(ϑ₀,1)}`. -/
def sliceU (U : Set (Jet p)) (x₀ : Jet p) : Set (P3Vec (p + 1)) := {v | slJet x₀.2.2 v ∈ U ∩ ball x₀ 1}

/-- `f_{(τ,θ),η} = exp L_η(τ,θ,β₀)`. -/
noncomputable def sliceF (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (β₀ : ℝ) (z : P3Vec (p + 1) × P3Vec r)
    (ω : Fin d → ℝ) : ℝ := Real.exp (L z.2 (slJet β₀ z.1) ω)

/-- `d_af = f ∂_aL`. -/
noncomputable def sliceD (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (β₀ : ℝ) (z : P3Vec (p + 1) × P3Vec r)
    (a : Fin (p + 1)) (ω : Fin d → ℝ) : ℝ :=
  sliceF L β₀ z ω * pd (L z.2) (slJet β₀ z.1) (slDir a) ω

/-- `d_{ab}f = f(∂_aL∂_bL + ∂_b∂_aL)`. -/
noncomputable def sliceD2 (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (β₀ : ℝ) (z : P3Vec (p + 1) × P3Vec r)
    (a b : Fin (p + 1)) (ω : Fin d → ℝ) : ℝ :=
  sliceF L β₀ z ω * (pd (L z.2) (slJet β₀ z.1) (slDir a) ω * pd (L z.2) (slJet β₀ z.1) (slDir b) ω +
    pd2 (L z.2) (slJet β₀ z.1) (slDir b) (slDir a) ω)

lemma sliceU_isOpen {U : Set (Jet p)} (hU : IsOpen U) (x₀ : Jet p) : IsOpen (sliceU U x₀) :=
  (hU.inter isOpen_ball).preimage (continuous_slJet _)

lemma slOf_mem_sliceU {U : Set (Jet p)} {x₀ : Jet p} (hx₀ : x₀ ∈ U) : slOf x₀ ∈ sliceU U x₀ := by
  show slJet x₀.2.2 (slOf x₀) ∈ U ∩ ball x₀ 1
  rw [slJet_slOf]; exact ⟨hx₀, mem_ball_self one_pos⟩

lemma wE_toLp (g : ℝ) (ω : Fin d → ℝ) :
    (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ^ (-g) = wE g ω := by
  rw [← eNorm_eq_norm_toLp]; rfl

section sliceAB

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

lemma AssHSU.γ_nonneg (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (j : Fin p) : 0 ≤ γ j :=
  ((hH.F η0 hH.η0_mem).order j).1

/-- First derivatives along the slice directions, uniformly over `H`: `|∂_aL| ≤ K₁w_{γ_a}`. -/
lemma AssHSU.slice_pd_bound (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ e ∈ H, ∀ x ∈ U, ∀ a ω, |pd (L e) x (slDir a) ω| ≤ K * wE (slγ γ a) ω := by
  obtain ⟨C1, hC1⟩ := slice_assF1_unif hH.toAssHS
  refine ⟨1 + |C1|, by linarith [abs_nonneg C1], fun e he x hx a ω => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) a
  · rw [show slDir (0 : Fin (p + 1)) = (eTau : Jet p) from rfl, show slγ γ 0 = 0 from rfl,
      pd_tau_of_logScale (hH.logScale e he)]
    simp only [Partials19b.wEnv, neg_zero, Real.rpow_zero, mul_one, abs_one]
    linarith [abs_nonneg C1]
  · rw [show slDir (Fin.succ j) = (eTh j : Jet p) from rfl, show slγ γ (Fin.succ j) = γ j from rfl]
    have hw := Partials19b.wEnv_nonneg (γ j) ω
    refine ((hC1 e he x hx ω).1 j).trans (mul_le_mul_of_nonneg_right ?_ hw)
    linarith [le_abs_self C1]

/-- Second derivatives along the slice directions, uniformly over `H`: `|∂_b∂_aL| ≤ K₂w_{γ_a}w_{γ_b}`. -/
lemma AssHSU.slice_pd2_bound (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ H, ∀ x ∈ U, ∀ a b ω,
      |pd2 (L e) x (slDir b) (slDir a) ω| ≤ K * (wE (slγ γ a) ω * wE (slγ γ b) ω) := by
  obtain ⟨C2, hC2⟩ := hH.second_unif
  refine ⟨|C2|, abs_nonneg _, fun e he x hx a b ω => ?_⟩
  have hLS := hH.logScale e he
  refine Fin.cases ?_ (fun k => ?_) b
  · rw [show slDir (0 : Fin (p + 1)) = (eTau : Jet p) from rfl, pd2_tau_left hLS, abs_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (Partials19b.wEnv_nonneg _ _) (Partials19b.wEnv_nonneg _ _))
  · refine Fin.cases ?_ (fun j => ?_) a
    · rw [show slDir (0 : Fin (p + 1)) = (eTau : Jet p) from rfl, pd2_tau_right hLS, abs_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (Partials19b.wEnv_nonneg _ _) (Partials19b.wEnv_nonneg _ _))
    · rw [show slDir (Fin.succ j) = (eTh j : Jet p) from rfl, show slDir (Fin.succ k) = (eTh k : Jet p) from rfl,
        show slγ γ (Fin.succ j) = γ j from rfl, show slγ γ (Fin.succ k) = γ k from rfl]
      refine ((hC2 e he x hx ω).1 k j).trans ?_
      rw [mul_comm (wE (γ j) ω)]
      exact mul_le_mul_of_nonneg_right (le_abs_self C2)
        (mul_nonneg (Partials19b.wEnv_nonneg _ _) (Partials19b.wEnv_nonneg _ _))

/-- **Assumptions A–B on the slice `U_s × H`, constants uniform over `H`** (Euclidean form). -/
theorem AssHSU.slice_AB (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) : ∃ c C A : ℝ, P3AssABEuclid (sliceU U x₀ ×ˢ H) (sliceF L x₀.2.2) (sliceD L x₀.2.2)
      (sliceD2 L x₀.2.2) (slγ γ) c C A (2 * x₀.2.2) := by
  obtain ⟨c, C, hc, hC, hA⟩ := slice_assA_unif hH.toAssHS hU hUc hx₀
  obtain ⟨K1, hK1, h1⟩ := hH.slice_pd_bound
  obtain ⟨K2, hK2, h2⟩ := hH.slice_pd2_bound
  have hγ := slγ_nonneg hH.γ_nonneg
  refine ⟨c, C, K2 + K1 ^ 2, ⟨hc, by positivity, ?_, hγ, fun z hz ω => ?_, fun z hz ω => ?_,
    fun z hz a ω => ?_, fun z hz a b ω => ?_⟩⟩
  · have := (hH.E η0 hH.η0_mem).decay; linarith
  · rw [← eNorm_eq_norm_toLp, show -(2 * x₀.2.2) = -2 * x₀.2.2 by ring]
    exact (hA z.2 hz.2 _ hz.1.1 hz.1.2 rfl ω).1
  · rw [← eNorm_eq_norm_toLp, show -(2 * x₀.2.2) = -2 * x₀.2.2 by ring]
    exact (hA z.2 hz.2 _ hz.1.1 hz.1.2 rfl ω).2
  · rw [wE_toLp]
    unfold sliceD
    have hf : 0 < sliceF L x₀.2.2 z ω := Real.exp_pos _
    rw [abs_mul, abs_of_pos hf]
    have hp := h1 z.2 hz.2 _ hz.1.1 a ω
    have hw := Partials19b.wEnv_nonneg (slγ γ a) ω
    calc sliceF L x₀.2.2 z ω * |pd (L z.2) (slJet x₀.2.2 z.1) (slDir a) ω|
        ≤ sliceF L x₀.2.2 z ω * (K1 * wE (slγ γ a) ω) := mul_le_mul_of_nonneg_left hp hf.le
      _ ≤ sliceF L x₀.2.2 z ω * ((K2 + K1 ^ 2) * wE (slγ γ a) ω) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hw) hf.le
          nlinarith
      _ = _ := by ring
  · rw [wE_toLp, wE_toLp]
    unfold sliceD2
    have hf : 0 < sliceF L x₀.2.2 z ω := Real.exp_pos _
    rw [abs_mul, abs_of_pos hf]
    have hpa := h1 z.2 hz.2 _ hz.1.1 a ω
    have hpb := h1 z.2 hz.2 _ hz.1.1 b ω
    have hp2 := h2 z.2 hz.2 _ hz.1.1 a b ω
    have hwa := Partials19b.wEnv_nonneg (slγ γ a) ω
    have hwb := Partials19b.wEnv_nonneg (slγ γ b) ω
    have hprod : |pd (L z.2) (slJet x₀.2.2 z.1) (slDir a) ω * pd (L z.2) (slJet x₀.2.2 z.1) (slDir b) ω| ≤
        K1 ^ 2 * (wE (slγ γ a) ω * wE (slγ γ b) ω) := by
      rw [abs_mul]
      calc _ ≤ (K1 * wE (slγ γ a) ω) * (K1 * wE (slγ γ b) ω) :=
            mul_le_mul hpa hpb (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add hprod hp2)
    calc sliceF L x₀.2.2 z ω * |_| ≤ sliceF L x₀.2.2 z ω *
          (K1 ^ 2 * (wE (slγ γ a) ω * wE (slγ γ b) ω) + K2 * (wE (slγ γ a) ω * wE (slγ γ b) ω)) :=
          mul_le_mul_of_nonneg_left hsum hf.le
      _ = _ := by ring

end sliceAB

/-! ## The slice as a `P3FoldModelABH` -/

/-- The linear part of `(τ,θ) ↦ (τ,θ,β₀)` on the coordinates `ℝ^{p+1}`. -/
noncomputable def slLinCLM : (Fin (p + 1) → ℝ) →L[ℝ] Jet p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => (t 0, fun j => t (Fin.succ j), 0)
      map_add' := fun s t => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext j) <;> simp
      map_smul' := fun c t => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext j) <;> simp }

lemma slLinCLM_single (a : Fin (p + 1)) : slLinCLM (p := p) (Pi.single a 1) = slDir a := by
  show ((Pi.single a (1 : ℝ) : Fin (p + 1) → ℝ) 0, fun j => (Pi.single a (1 : ℝ) : Fin (p + 1) → ℝ) (Fin.succ j),
    (0 : ℝ)) = slDir a
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [slDir, Fin.cases_zero, eTau]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext i; simp [Pi.single_apply, Fin.succ_ne_zero]
    · simp
  · simp only [slDir, Fin.cases_succ, eTh]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
    · ext i; simp [Pi.single_apply, Fin.succ_inj]
    · simp

lemma hasFDerivAt_slJet (β₀ : ℝ) (t : Fin (p + 1) → ℝ) :
    HasFDerivAt (fun t : Fin (p + 1) → ℝ => slJet β₀ (WithLp.toLp 2 t)) (slLinCLM (p := p)) t := by
  have := ((slLinCLM (p := p)).hasFDerivAt (x := t)).const_add ((0, 0, β₀) : Jet p)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show slJet β₀ (WithLp.toLp 2 s) = (0, 0, β₀) + (s 0, fun j => s (Fin.succ j), 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [slJet]

section sliceModel

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

lemma AssHSU.measurable_L (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {e : P3Vec r} (he : e ∈ H) {y : Jet p}
    (hy : y ∈ U) : Measurable (L e y) := by
  have := ((hH.E e he).cont y hy).measurable.log
  simpa [Real.log_exp] using this

variable (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 1) → ℝ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- **The `β = β₀` slice of an `AssHSU` model as a known-smoothness model** (`P3FoldModelABH (p+1) r d`):
`U_s = {(τ,θ) : (τ,θ,β₀) ∈ U ∩ B(ϑ₀,1)}`, nuisance set `H`, `f_{(τ,θ),η} = exp L_η(τ,θ,β₀)`, `d_af = f∂_aL`,
`d_{ab}f = f(∂_aL∂_bL + ∂_b∂_aL)`, orders `(0, γ)`, `s = 2β₀`; Assumptions A–B on `U_s × H` with constants
uniform over `H` (`AssHSU.slice_AB`); grid design `(N, h, m)`, any norming `Δ`, no noise coordinate. -/
noncomputable def sliceModel : P3FoldModelABH (p + 1) r d where
  N := N
  ϑ0 := slOf x₀
  η0 := η0
  Δ := Δ
  noise := none
  h := h
  m := m
  U := sliceU U x₀
  H := H
  fθ := sliceF L x₀.2.2
  dθ := sliceD L x₀.2.2
  d2θ := sliceD2 L x₀.2.2
  γ := slγ γ
  c := Classical.choose (hH.slice_AB hU hUc hx₀)
  C := Classical.choose (Classical.choose_spec (hH.slice_AB hU hUc hx₀))
  A := Classical.choose (Classical.choose_spec (Classical.choose_spec (hH.slice_AB hU hUc hx₀)))
  s := 2 * x₀.2.2
  hAB := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hH.slice_AB hU hUc hx₀)))
  U_open := sliceU_isOpen hU x₀
  ϑ0_mem := slOf_mem_sliceU hx₀
  η0_mem := hH.η0_mem
  hdiff z hz a ω := by
    set y := slJet x₀.2.2 z.1
    have hy : y ∈ U := hz.1.1
    have hd : DifferentiableAt ℝ (fun x => L z.2 x ω) y := diffAt_L (hH.F z.2 hz.2).smooth hU hy ω
    have hl : HasDerivAt (fun t : ℝ => y + t • slDir a) (slDir a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slDir a)).const_add y
    have h1 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).exp
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, zero_smul, add_zero, pd_eq_fderiv hd, sliceD, sliceF, y]
    · simp only [Function.comp_apply, sliceF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, slJet_add_single, y]
  fθ_meas z hz := ((hH.E z.2 hz.2).cont _ hz.1.1).measurable
  dθ_meas z hz a := ((hH.E z.2 hz.2).cont _ hz.1.1).measurable.mul
    (measurable_pd_of_open hU hz.1.1 (fun y hy => hH.measurable_L hz.2 hy)
      (fun ω => diffAt_L (hH.F z.2 hz.2).smooth hU hz.1.1 ω) _)
  Δ_pos := hΔ
  hh := hh
  hh1 := hh1
  hm := hm

lemma sliceModel_fθ : (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).fθ = sliceF L x₀.2.2 := rfl
lemma sliceModel_dθ : (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).dθ = sliceD L x₀.2.2 := rfl
lemma sliceModel_γ : (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).γ = slγ γ := rfl

/-- **The `C²`-in-`ϑ` clause of Assumption B on the slice** (`AssBC2H`): `d_af`, `d_{ab}f` are the Fréchet partials
in `(τ,θ)`, and `d_{ab}f` is continuous on the slice of `U_s × H`. -/
theorem sliceModel_assBC2H : (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).AssBC2H := by
  set M := sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm
  refine ⟨fun e => ?_, fun z hz ω => ?_, fun z hz a ω => ?_, fun e a b ω => ?_⟩
  · by_cases he : e ∈ H
    · convert (sliceU_isOpen hU x₀).preimage (PiLp.continuous_toLp 2 (fun _ : Fin (p + 1) => ℝ)) using 1
      ext t
      simp [P3FoldModelABH.ΘcH, M, sliceModel, he]
    · convert isOpen_empty using 1
      ext t
      simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ht => he ht.2
  · have hv : slJet x₀.2.2 (WithLp.toLp 2 z.1) ∈ U := hz.1.1
    have hS := (hH.F z.2 hz.2).smooth
    have hc := hasFDerivAt_slJet (p := p) x₀.2.2 z.1
    have hG := (diffAt_L hS hU hv ω).hasFDerivAt
    have h1 := (hG.comp z.1 hc).exp
    refine h1.congr_fderiv (clm_ext_single fun a => ?_)
    rw [FinRep.sum_smul_proj_single]
    simp [slLinCLM_single, pd_eq_fderiv (diffAt_L hS hU hv ω), M, sliceModel, sliceD, sliceF]
  · have hv : slJet x₀.2.2 (WithLp.toLp 2 z.1) ∈ U := hz.1.1
    have hS := (hH.F z.2 hz.2).smooth
    have hc := hasFDerivAt_slJet (p := p) x₀.2.2 z.1
    have hG := (diffAt_L hS hU hv ω).hasFDerivAt
    have hg := (diffAt_pd hS hU hv (slDir a) ω).hasFDerivAt
    have h1 := (hG.comp z.1 hc).exp
    have h2 := hg.comp z.1 hc
    have h3 := h1.mul h2
    refine h3.congr_fderiv (clm_ext_single fun b => ?_)
    rw [FinRep.sum_smul_proj_single]
    simp [slLinCLM_single, pd2_eq_fderiv hS hU hv, pd_eq_fderiv (diffAt_L hS hU hv ω), M, sliceModel, sliceD2,
      sliceF]
    ring
  · intro t ht
    have he : e ∈ H := ht.2
    have hS := (hH.F e he).smooth
    set S := {t : Fin (p + 1) → ℝ | (t, e) ∈ M.ΘcH}
    have hc : ContinuousOn (fun t : Fin (p + 1) → ℝ => slJet x₀.2.2 (WithLp.toLp 2 t)) S :=
      ((continuous_slJet _).comp (PiLp.continuous_toLp 2 _)).continuousOn
    have hmap : Set.MapsTo (fun t : Fin (p + 1) → ℝ => slJet x₀.2.2 (WithLp.toLp 2 t)) S U := fun t ht => ht.1.1
    have hL : ContinuousOn (fun t => L e (slJet x₀.2.2 (WithLp.toLp 2 t)) ω) S := (hS ω).continuousOn.comp hc hmap
    have hpd : ∀ w, ContinuousOn (fun t => pd (L e) (slJet x₀.2.2 (WithLp.toLp 2 t)) w ω) S := fun w =>
      (continuousOn_pd hS hU w ω).comp hc hmap
    have hpd2 : ∀ z w, ContinuousOn (fun t => pd2 (L e) (slJet x₀.2.2 (WithLp.toLp 2 t)) z w ω) S := fun z w =>
      (continuousOn_pd2 hS hU z w ω).comp hc hmap
    exact (hL.rexp.mul (((hpd _).mul (hpd _)).add (hpd2 _ _))) t ht

end sliceModel

/-! ## Assumption C for the slice from Assumption G -/

section sliceC

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 1) → ℝ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- The score symbols of the slice at `(ϑ₀,η₀)` are the centred symbols of the `(τ,θ)` coordinates. -/
lemma sliceModel_sym0 (n : ℕ) (a : Fin (p + 1)) :
    (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).toAB.sym0 n a =
      centSym (L η0) x₀ (h n) (Fin.castSucc a) := by
  set M := sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm
  have hp : M.pH (M.ϑ0, M.η0) = (M.ϑ0, M.η0) := M.pH_of_mem M.η0_mem
  funext ω
  show foldSum (h n) (M.dθ (M.pH (M.ϑ0, M.η0)) a) ω / foldSum (h n) (M.fθ (M.pH (M.ϑ0, M.η0))) ω = _
  rw [hp]
  have e1 : sliceD L x₀.2.2 (slOf x₀, η0) a = fun η => Real.exp (L η0 x₀ η) * pd (L η0) x₀ (slDir a) η := by
    funext η; simp [sliceD, sliceF]
  have e2 : sliceF L x₀.2.2 (slOf x₀, η0) = fun η => Real.exp (L η0 x₀ η) := by
    funext η; simp [sliceF]
  simp only [centSym, centLin_castSucc, M, sliceModel, e1, e2]

/-- The Whittle information of the slice is the `(τ,θ)` principal block of the centred one. -/
lemma sliceModel_Jmat (cD : ℝ) (n : ℕ) :
    (sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm).toAB.Jmat cD n =
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n).submatrix Fin.castSucc Fin.castSucc := by
  ext a b
  simp only [P3FoldModelAB.Jmat, p3JmatS, Matrix.submatrix_apply, Matrix.of_apply, sliceModel_sym0]
  rfl

/-- **Assumption C for the slice from Assumption G at `η₀`** (`ass:H`(ii)): the growth bound (`hC1`) and the
limit of the normed Whittle information (`hC2`), with limit the `(τ,θ)` principal block of `Γ`, positive definite. -/
theorem sliceModel_assC_of_G (hd : 1 ≤ d) {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    let M := sliceModel hH hU hUc hx₀ N Δ h m hΔ hh hh1 hm
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    (∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.toAB.Jmat cD n a a) ∧
    Tendsto (fun n => P3norm ((M.toAB.withJNorm cD).Δ n) (M.toAB.Jmat cD n)) atTop
      (𝓝 (Γ.submatrix Fin.castSucc Fin.castSucc)) ∧ (Γ.submatrix Fin.castSucc Fin.castSucc).PosDef := by
  intro M cD
  obtain ⟨C, hC⟩ := hG
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hJ : ∀ n a, M.toAB.Jmat cD n a a =
      cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
        centSym (L η0) x₀ (h n) (Fin.castSucc a) ω * centSym (L η0) x₀ (h n) (Fin.castSucc a) ω := by
    intro n a
    rw [sliceModel_Jmat]; rfl
  have hJpos : ∀ n a, 0 < M.toAB.Jmat cD n a a := fun n a => by
    rw [hJ]
    exact centJ_pos hH.γ_nonneg hd (hh n) (hh1 n) hcD _ (hC n (Fin.castSucc a))
  have hnorm : ∀ n a, (M.toAB.withJNorm cD).Δ n a = centDelta Dd (L η0) x₀ h n (Fin.castSucc a) := by
    intro n a
    show M.toAB.normD cD n a = _
    unfold P3FoldModelAB.normD
    rw [ite_eq_left (hJpos n a), hJ]
    rfl
  refine ⟨⟨C, fun n a => ?_⟩, ?_, hΓ.submatrix (Fin.castSucc_injective _)⟩
  · have := hC n (Fin.castSucc a)
    rw [hJ]
    simp only [centEnv_castSucc] at this
    exact this
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hG2 (Fin.castSucc a)) (Fin.castSucc b)
    refine this.congr fun n => ?_
    rw [P3norm_apply, P3norm_apply, hnorm, hnorm, sliceModel_Jmat]
    rfl

end sliceC

end MLEJets.Bridge
