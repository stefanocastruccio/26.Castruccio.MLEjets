import MLEJets.Bridge.GridSliceModel
import MLEJets.Bridge.GridPaperF

/-!
# Main-text `thm:grid` (a)–(c) for one family: known smoothness as the `β = β₀` slice

Paper `sections/part1.tex`, `thm:grid`; `supp/part3.tex`, `ass:H`: one family `f_{ϑ,η}`, `ϑ = (τ,θ,β)`, with
Assumptions E–G (smoothness unknown) and `ass:H` with the uniform-constant clause (`AssHSU`). The known-smoothness
model is its `β = β₀` slice (`sliceModel`, a `P3FoldModelABH`), with Assumptions A–B uniform over `H`
(`AssHSU.slice_AB`), the `C²` clause (`sliceModel_assBC2H`) and Assumption C from Assumption G
(`sliceModel_assC_of_G`, limit the `(τ,θ)` block of `Γ`).

* `AssHSU.pd_even`: evenness of `ω ↦ ∂_vL(x,ω)` on `U` (from evenness of `f`);
* **`grid_paper_F_unified`**: for one `AssHSU` family, (known smoothness, the slice) (a), the minimax bound and
  (b) of `grid_paper_F_known`, with `Γ_s = Γ_{(τ,θ),(τ,θ)}`; and (c) (unknown smoothness, centred coordinates) (a),
  the minimax bound and (b) of `grid_paper_F_unknown`, both at `η₀`, under one Assumption G.
  Still taken as hypotheses for the slice: the `ω`-regularity at the truth ((B2) at `(ϑ₀,η)`, `η ∈ H`, with one
  constant) and `ass:H`(i) in the density form `P3AssHi` on some `H'' ⊇ H`.
* `AssHSU.slice_omega_reg`: (B2) of the slice at the truth, one constant over `H` (from `AssHSU.grad_unif`);
  **`grid_paper_F_unified'`**: `grid_paper_F_unified` with these discharged; the only slice hypothesis left is
  `ass:H`(i) in the density form (`P3AssHi`).
* `MaternNuisD3.nassHSU`: the Matérn nuisance family (`d ≤ 3`) satisfies `AssHSU`;
  `grid_paper_F_unified_witness`: `nassHSU` and the existing Matérn witnesses (`grid_paper_F_witness`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wE" => MLEJets.Partials19b.wEnv

section unified

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- Evenness of `ω ↦ ∂_vL_η(x,ω)` at `x ∈ U` (`U` open), from evenness of `f_{·,η}` on `U`. -/
lemma AssHSU.pd_even (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) {e : P3Vec r} (he : e ∈ H)
    {x : Jet p} (hx : x ∈ U) (v : Jet p) (ω : Fin d → ℝ) : pd (L e) x v (-ω) = pd (L e) x v ω := by
  unfold pd
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ U :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  refine Filter.EventuallyEq.deriv_eq (hev.mono fun t ht => ?_)
  have := (hH.E e he).even _ ht ω
  exact Real.exp_injective this

/-- Evenness of the slice scores at the truth. -/
lemma AssHSU.sliceD_even (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (a : Fin (p + 1)) (ω : Fin d → ℝ) :
    sliceD L x₀.2.2 (slOf x₀, η0) a (-ω) = sliceD L x₀.2.2 (slOf x₀, η0) a ω := by
  simp only [sliceD, sliceF, slJet_slOf]
  rw [(hH.E η0 hH.η0_mem).even x₀ hx₀, hH.pd_even hU hH.η0_mem hx₀]

/-- `2γ_a ≤ d` for the slice orders. -/
lemma AssHSU.slγ_le (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (a : Fin (p + 1)) : 2 * slγ γ a ≤ d := by
  refine Fin.cases ?_ (fun j => ?_) a
  · show 2 * (0 : ℝ) ≤ d; simp
  · show 2 * γ j ≤ d; have := ((hH.F η0 hH.η0_mem).order j).2; linarith

/-- **`ω`-regularity of the slice at the truth, one constant over `H`** (from `AssHSU.grad_unif`, F(i) at `η₀` and
the regularity of F(iii)): (B2) for `f_{(ϑ₀,η)}`, `η ∈ H`, and for `d_af_{(ϑ₀,η₀)}`. -/
theorem AssHSU.slice_omega_reg (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hx₀ : x₀ ∈ U) :
    ∃ Aω : ℝ, 0 ≤ Aω ∧
      (∀ e ∈ H, ∀ ω, HasFDerivAt (sliceF L x₀.2.2 (slOf x₀, e))
          (Real.exp (L e x₀ ω) • fderiv ℝ (L e x₀) ω) ω ∧
        ‖Real.exp (L e x₀ ω) • fderiv ℝ (L e x₀) ω‖ ≤
          Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * sliceF L x₀.2.2 (slOf x₀, e) ω) ∧
      (∀ a ω, HasFDerivAt (sliceD L x₀.2.2 (slOf x₀, η0) a)
          (Real.exp (L η0 x₀ ω) • (pd (L η0) x₀ (slDir a) ω • fderiv ℝ (L η0 x₀) ω +
            fderiv ℝ (pd (L η0) x₀ (slDir a)) ω)) ω ∧
        ‖Real.exp (L η0 x₀ ω) • (pd (L η0) x₀ (slDir a) ω • fderiv ℝ (L η0 x₀) ω +
            fderiv ℝ (pd (L η0) x₀ (slDir a)) ω)‖ ≤
          Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-slγ γ a) * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ *
            sliceF L x₀.2.2 (slOf x₀, η0) ω) := by
  obtain ⟨C, hC⟩ := hH.grad_unif
  obtain ⟨K1, hK1, hpd⟩ := hH.slice_pd_bound
  set B := √d * |C|
  have hB : 0 ≤ B := by positivity
  have eF : ∀ e, sliceF L x₀.2.2 (slOf x₀, e) = fun ω => Real.exp (L e x₀ ω) := fun e => by
    funext ω; simp [sliceF]
  have eD : ∀ a, sliceD L x₀.2.2 (slOf x₀, η0) a = fun ω => Real.exp (L η0 x₀ ω) * pd (L η0) x₀ (slDir a) ω :=
    fun a => by funext ω; simp [sliceD, sliceF]
  have w1 : ∀ ω : Fin d → ℝ, wE 1 ω = (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ := fun ω => by
    rw [← wE_toLp, Real.rpow_neg_one]
  have hLb : ∀ e ∈ H, ∀ ω, ‖fderiv ℝ (L e x₀) ω‖ ≤ B * wE 1 ω := fun e he ω => by
    have hw := Partials19b.wEnv_nonneg 1 ω
    calc _ ≤ √d * gradNorm (L e x₀) ω :=
          norm_fderiv_le_sqrt_mul_gradNorm ((hH.F e he).regular.1.differentiable one_ne_zero ω)
      _ ≤ √d * (|C| * wE 1 ω) := mul_le_mul_of_nonneg_left
          (((hC e he ω).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hpdD : ∀ a, Differentiable ℝ (pd (L η0) x₀ (slDir a)) ∧
      ∀ ω, ‖fderiv ℝ (pd (L η0) x₀ (slDir a)) ω‖ ≤ B * (wE (slγ γ a) ω * wE 1 ω) := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · have e1 : pd (L η0) x₀ (slDir 0) = fun _ => (1 : ℝ) := by
        funext ω; exact pd_tau_of_logScale (hH.logScale η0 hH.η0_mem) x₀ ω
      rw [e1]
      refine ⟨differentiable_const _, fun ω => ?_⟩
      simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg hB (mul_nonneg (Partials19b.wEnv_nonneg _ _) (Partials19b.wEnv_nonneg _ _))
    · rw [show slDir (Fin.succ j) = (eTh j : Jet p) from rfl, show slγ γ (Fin.succ j) = γ j from rfl]
      have hr := ((hH.F η0 hH.η0_mem).regular.2.2.1 j).differentiable one_ne_zero
      refine ⟨hr, fun ω => ?_⟩
      have hw := mul_nonneg (Partials19b.wEnv_nonneg (γ j) ω) (Partials19b.wEnv_nonneg 1 ω)
      calc _ ≤ √d * gradNorm (pd (L η0) x₀ (eTh j)) ω := norm_fderiv_le_sqrt_mul_gradNorm (hr ω)
        _ ≤ √d * (|C| * (wE (γ j) ω * wE 1 ω)) := mul_le_mul_of_nonneg_left
            (((hC η0 hH.η0_mem ω).2.1 j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw))
            (Real.sqrt_nonneg _)
        _ = _ := by ring
  refine ⟨(K1 + 1) * B, by positivity, fun e he ω => ⟨?_, ?_⟩, fun a ω => ⟨?_, ?_⟩⟩
  · rw [eF]; exact (((hH.F e he).regular.1.differentiable one_ne_zero ω).hasFDerivAt).exp
  · rw [eF, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← w1]
    have hw := Partials19b.wEnv_nonneg 1 ω
    have := hLb e he ω
    have : B * wE 1 ω ≤ (K1 + 1) * B * wE 1 ω := mul_le_mul_of_nonneg_right (by nlinarith) hw
    nlinarith [Real.exp_pos (L e x₀ ω), norm_nonneg (fderiv ℝ (L e x₀) ω)]
  · rw [eD]
    have h1 := ((hH.F η0 hH.η0_mem).regular.1.differentiable one_ne_zero ω).hasFDerivAt.exp
    have h2 := ((hpdD a).1 ω).hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  · rw [eF, ← w1, wE_toLp, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hwa := Partials19b.wEnv_nonneg (slγ γ a) ω
    have hw1 := Partials19b.wEnv_nonneg 1 ω
    have hp := hpd η0 hH.η0_mem x₀ hx₀ a ω
    have hL := hLb η0 hH.η0_mem ω
    have hD := (hpdD a).2 ω
    have hsum : ‖pd (L η0) x₀ (slDir a) ω • fderiv ℝ (L η0 x₀) ω + fderiv ℝ (pd (L η0) x₀ (slDir a)) ω‖ ≤
        (K1 + 1) * B * wE (slγ γ a) ω * wE 1 ω := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have : |pd (L η0) x₀ (slDir a) ω| * ‖fderiv ℝ (L η0 x₀) ω‖ ≤ (K1 * wE (slγ γ a) ω) * (B * wE 1 ω) :=
        mul_le_mul hp hL (norm_nonneg _) (by positivity)
      nlinarith
    calc Real.exp (L η0 x₀ ω) * ‖_‖ ≤ Real.exp (L η0 x₀ ω) * ((K1 + 1) * B * wE (slγ γ a) ω * wE 1 ω) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by ring

/-- **Main-text `thm:grid` (a)–(c) for one family** (`ass:H` with the uniform-constant clause, `AssHSU`;
Assumption G at `η₀`; the grid `hℤ^d ∩ D`, `h → 0`).
Known smoothness = the `β = β₀` slice `sliceModel` (Assumptions A–B uniform over `H`, `C²` clause, Assumption C
from G with `Γ_s = Γ_{(τ,θ),(τ,θ)}`, all derived): (a), the minimax bound and (b) of `grid_paper_F_known`.
Unknown smoothness (part (c)): (a), the minimax bound and (b) of `grid_paper_F_unknown` at `η* = η₀`.
Hypotheses kept for the slice: (B2) at the truth with one constant `Aω` for all `η ∈ H` (`hfω`, `hgω`, `hfH`), and
`ass:H`(i) in the density form (`hJ`, `P3AssHi` on some open convex `H'' ⊇ H`). The pilot enters, as in both
theorems, as `P3OP ∧ IsStageStat`. -/
theorem grid_paper_F_unified (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N)
    -- the slice: `ω`-regularity at the truth, one constant over `H`
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ ω, HasFDerivAt (sliceF L x₀.2.2 (slOf x₀, η0)) (f' ω) ω)
    (hfω' : ∀ ω, ‖f' ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * sliceF L x₀.2.2 (slOf x₀, η0) ω)
    {g' : Fin (p + 1) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a ω, ω ≠ 0 → HasFDerivAt (sliceD L x₀.2.2 (slOf x₀, η0) a) (g' a ω) ω)
    (hgω' : ∀ a ω, ω ≠ 0 → ‖g' a ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖) ^ (-slγ γ a) *
      (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * sliceF L x₀.2.2 (slOf x₀, η0) ω)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ H, ∀ ω, HasFDerivAt (sliceF L x₀.2.2 (slOf x₀, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * sliceF L x₀.2.2 (slOf x₀, e) ω)
    -- the slice: `ass:H`(i) in the density form
    {H'' : Set (P3Vec r)} {γ'' CN'' : ℝ} {dηfJ : P3Vec (p + 1) × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec (p + 1) × P3Vec r → Fin (p + 1) → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hJ : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).P3AssHi H'' γ'' CN''
      dηfJ dηdJ)
    (nobs : ℕ → ℝ) :
    (type_of% (P3FoldModelABH.grid_paper_F_known
      (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) (Nat.succ_pos p) hN As
      (sliceModel_assBC2H hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) hd hDm hDd hDd0 hDf hgrid hAω hfω hfω'
      ((hH.E η0 hH.η0_mem).even x₀ hx₀) (hH.sliceD_even hU hx₀) hgω hgω' htend
      hH.slγ_le
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).1 rfl nobs
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.1
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.2 hJ hfH hfH')) ∧
    (type_of% (grid_paper_F_unknown hH.toAssHS hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hH.η0_mem hG hG2 hΓ A)) := by
  exact ⟨(P3FoldModelABH.grid_paper_F_known
      (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) (Nat.succ_pos p) hN As
      (sliceModel_assBC2H hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) hd hDm hDd hDd0 hDf hgrid hAω hfω hfω'
      ((hH.E η0 hH.η0_mem).even x₀ hx₀) (hH.sliceD_even hU hx₀) hgω hgω' htend
      hH.slγ_le
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).1 rfl nobs
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.1
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.2 hJ hfH hfH'),
    (grid_paper_F_unknown hH.toAssHS hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hH.η0_mem hG hG2 hΓ A)⟩

/-- **`grid_paper_F_unified` with the `ω`-regularity of the slice derived** (`AssHSU.slice_omega_reg`): the only
slice hypothesis left is `ass:H`(i) in the density form (`hJ`). Conclusion: that of `grid_paper_F_unified`
(known smoothness = the slice: (a), minimax, (b); unknown smoothness: (a), minimax, (b)). -/
theorem grid_paper_F_unified' (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N)
    -- the slice: `ass:H`(i) in the density form
    {H'' : Set (P3Vec r)} {γ'' CN'' : ℝ} {dηfJ : P3Vec (p + 1) × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec (p + 1) × P3Vec r → Fin (p + 1) → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hJ : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).P3AssHi H'' γ'' CN''
      dηfJ dηdJ)
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_F_unified hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
      A As (hH.slice_omega_reg hx₀).choose_spec.1 (fun ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 η0 hH.η0_mem ω).1)
      (fun ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 η0 hH.η0_mem ω).2) (fun a ω _ => ((hH.slice_omega_reg hx₀).choose_spec.2.2 a ω).1)
      (fun a ω _ => ((hH.slice_omega_reg hx₀).choose_spec.2.2 a ω).2) (fun e he ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 e he ω).1)
      (fun e he ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 e he ω).2) hJ nobs) :=
  grid_paper_F_unified hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
      A As (hH.slice_omega_reg hx₀).choose_spec.1 (fun ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 η0 hH.η0_mem ω).1)
      (fun ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 η0 hH.η0_mem ω).2) (fun a ω _ => ((hH.slice_omega_reg hx₀).choose_spec.2.2 a ω).1)
      (fun a ω _ => ((hH.slice_omega_reg hx₀).choose_spec.2.2 a ω).2) (fun e he ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 e he ω).1)
      (fun e he ω => ((hH.slice_omega_reg hx₀).choose_spec.2.1 e he ω).2) hJ nobs

end unified

/-! ## Matérn witness of `AssHSU` (`d ≤ 3`, range a nuisance) -/

namespace MaternNuisD3

/-- **The Matérn nuisance model satisfies `ass:H` with the uniform-constant clause** (`AssHSU`): `nassHS`, F(ii)
(all second derivatives vanish) and F(iii) with one constant for all ranges `e ∈ B̄(c,ρ)`, `e₀ ≥ c₀ - ρ > 0`. -/
theorem nassHSU {d : ℕ} (hd3 : d ≤ 3) {τ₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {c η0 : P3Vec 1} {ρ ρ' : ℝ}
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) :
    AssHSU (nL (d := d)) (nX0 τ₀ β₀) (nU β₀) γ0 (Metric.closedBall c ρ) (Metric.ball c ρ') η0 2
      ((|β₀| + 1) * (2 * (1 + 1 / (c.ofLp 0 - ρ')))) dηL dηpd where
  toAssHS := nassHS hd3 hβ hρ hc hη0
  second_unif := ⟨0, fun e _ x _ ω => ⟨fun j => j.elim0, fun j => j.elim0, by rw [pd2_nL, abs_zero]⟩⟩
  grad_unif := by
    set a'' := c.ofLp 0 - ρ
    have ha'' : 0 < a'' := by simp only [a'']; linarith
    set K₀ := 2 * (1 + 1 / a'')
    have hK₀ : 0 < K₀ := by positivity
    set K₁ := 2 * (1 + 1 / (1 : ℝ))
    refine ⟨2 * |β₀| * K₀ + 2 * (K₀ + K₁), fun e he ω => ⟨?_, fun j => j.elim0, ?_⟩⟩
    all_goals
      set a := e.ofLp 0
      have haa : a'' ≤ a := by
        have h1 := MaternGrid.abs_coord_sub_le e c
        rw [Metric.mem_closedBall, dist_eq_norm] at he
        have := (abs_le.1 (h1.trans he)).1
        simp only [a'', a]; linarith
      have ha : 0 < a := lt_of_lt_of_le ha'' haa
      have hn := nsq_nonneg ω
      have hp : 0 < a + nsq ω := by linarith
      have hs := eNorm_nonneg ω
      have hw1 := Partials19b.wEnv_nonneg 1 ω
      have e1 : Partials19b.eNorm ω * (a + nsq ω)⁻¹ ≤ K₀ * Partials19b.wEnv 1 ω := by
        refine le_trans ?_ (mul_inv_le_wEnv_one ha'' ω)
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) hs
      have e3 : Partials19b.eNorm ω * (1 + nsq ω)⁻¹ ≤ K₁ * Partials19b.wEnv 1 ω := mul_inv_le_wEnv_one one_pos ω
      have hb := abs_nonneg β₀
    · have hD : HasDerivAt (fun r => τ₀ - β₀ * Real.log (a + r)) (-(β₀ * (1 / (a + nsq ω)))) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').const_mul β₀ |>.const_sub τ₀
        simpa using this
      have hfun : nL (d := d) e (nX0 τ₀ β₀) = fun ω => (fun r => τ₀ - β₀ * Real.log (a + r)) (nsq ω) := rfl
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      rw [abs_neg, abs_mul, one_div, abs_of_pos (inv_pos.2 hp)]
      have h1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * |β₀|)
      have eq : 2 * (|β₀| * (a + nsq ω)⁻¹) * Partials19b.eNorm ω =
          2 * |β₀| * (Partials19b.eNorm ω * (a + nsq ω)⁻¹) := by ring
      have : 0 ≤ (2 * (K₀ + K₁)) * Partials19b.wEnv 1 ω := mul_nonneg (by positivity) hw1
      have eq2 : (2 * |β₀| * K₀ + 2 * (K₀ + K₁)) * Partials19b.wEnv 1 ω =
        2 * |β₀| * (K₀ * Partials19b.wEnv 1 ω) + (2 * (K₀ + K₁)) * Partials19b.wEnv 1 ω := by ring
      rw [eq, eq2]; exact h1.trans (le_add_of_nonneg_right this)
    · have hfun : (fun ω : Fin d → ℝ => pd (nL e) (nX0 τ₀ β₀) eBe ω + Real.log (1 + nsq ω)) =
          fun ω => (fun r => -Real.log (a + r) + Real.log (1 + r)) (nsq ω) := by
        funext ω; rw [pd_nL]; simp [eBe, a]
      have hp1 : 0 < 1 + nsq ω := by linarith
      have hD : HasDerivAt (fun r => -Real.log (a + r) + Real.log (1 + r))
          (-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)) (nsq ω) := by
        have := (((hasDerivAt_id (nsq ω)).const_add a).log hp.ne').neg.add
          (((hasDerivAt_id (nsq ω)).const_add 1).log hp1.ne')
        exact this
      rw [hfun, gradNorm_radial hD.differentiableAt, hD.deriv]
      have h1 : |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| ≤ (a + nsq ω)⁻¹ + (1 + nsq ω)⁻¹ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, one_div, one_div, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 hp1)]
      have h2 : 2 * |-(1 / (a + nsq ω)) + 1 / (1 + nsq ω)| * Partials19b.eNorm ω ≤
          2 * (Partials19b.eNorm ω * (a + nsq ω)⁻¹ + Partials19b.eNorm ω * (1 + nsq ω)⁻¹) := by nlinarith
      have : 0 ≤ (2 * |β₀| * K₀) * Partials19b.wEnv 1 ω := mul_nonneg (by positivity) hw1
      nlinarith

end MaternNuisD3

/-- **Witnesses for `grid_paper_F_unified`**: the Matérn nuisance family (`d ≤ 3`, range `e ∈ B̄(c,ρ)` a nuisance,
`ν` a jet coordinate) satisfies `AssHSU` (`nassHSU`); and the existing Matérn witnesses of `thm:grid`
(`grid_paper_F_witness`: known `ν` on `gridParams`, unknown `ν` via `maternNuis_grid_paper_F`). -/
theorem grid_paper_F_unified_witness :
    (type_of% @MaternNuisD3.nassHSU) ∧ (type_of% @grid_paper_F_witness) :=
  ⟨@MaternNuisD3.nassHSU, @grid_paper_F_witness⟩

end MLEJets.Bridge
