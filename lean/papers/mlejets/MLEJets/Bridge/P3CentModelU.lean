import MLEJets.Bridge.GridCentGlobalGrid

/-!
# The unclipped centred model (`Θ'ₙ = A_h⁻¹U`)

Paper: `supp/part3.tex`, `sec:unknown` (centred coordinates) and `ass:K` (`Θ'` an open convex neighbourhood of the
box `Θ`, smoothness in `[β₋,β₊]`, `β₋ > d/2`, with the bounds of `ass:K`(i) uniform on `Θ'`).

`centModel` clips its parameter domain to `A_h⁻¹(U ∩ B(ϑ₀,1)) ∩ {|β-β₀| < ε₀/2}`, which forces the restriction
`Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` on the parameter box of `thm:grid` (unknown smoothness). With the uniform bounds of
`ass:K`(i) (`centAssKi`) the clipping is not needed:

* `centU_consts` (from `ass:K`(i), Assumption F(i)): with `s = β₋ + d/2 > d`, `f_y ≤ B₀(1+|ω|)^{-s}` and
  `|f_y∂_{A_he_a}L(y,·)| ≤ B₀(1 + 2|log(1/h)|)(1+|ω|)^{-s}` for every `y ∈ U` (the `β`-score's `log(1+|ω|²)` is absorbed
  by `(1+|ω|)^{β₋ - d/2}`);
* `centModelU`: the centred model as a `P3FoldModelN` with `Θ'ₙ = A_h⁻¹U` (open), the same densities and
  scores as `centModel`;
* `centModelU_fuN_eq`: on `{u : ϑ₀ + Δₙu ∈ cmTheta}` the two models have the same density `f_{u}`.

 the chain of `grid_paper_globalmle_unknown` still runs
on `centModel`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d r : ℕ}

/-- **Uniform decay of `f_y` and of the centred scores on `U`** (`ass:K`(i), Assumption F(i)). -/
theorem centU_consts {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hK : centAssKi L U γ) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ s B0 : ℝ, (d : ℝ) < s ∧ 0 ≤ B0 ∧ ∀ h, 0 < h → ∀ y ∈ U, ∀ ω : Fin d → ℝ,
      Real.exp (L y ω) ≤ B0 * (1 + ‖ω‖) ^ (-s) ∧
      ∀ a, |Real.exp (L y ω) * pd L y (centLin h (EuclideanSpace.single a 1)) ω| ≤
        B0 * (1 + 2 * |Real.log (1 / h)|) * (1 + ‖ω‖) ^ (-s) := by
  obtain ⟨⟨βm, hβm, hβU⟩, ⟨c, C, hc, hCb⟩, -, -⟩ := hK
  obtain ⟨C1, hC1, hpd⟩ := abs_pd_le_of_comp hF hU hx₀ hLS
  have hd0 := Nat.cast_nonneg (α := ℝ) d
  set ε := (2 * βm - d) / 2 with hεdef
  have hε : 0 < ε := by simp only [ε]; linarith
  set K1 := 1 + p * C1 + C1 + 2 / ε with hK1
  have hK1' : 1 ≤ K1 := by have : 0 ≤ 2 / ε := by positivity
                           have : (0 : ℝ) ≤ p * C1 := by positivity
                           simp only [K1]; linarith
  refine ⟨2 * βm - ε, max C 0 * K1, by simp only [ε]; linarith, by positivity, fun h hh y hy ω => ?_⟩
  have hen := Partials19b.eNorm_nonneg ω
  have hyβ := hβU y hy
  have hexp : Real.exp (L y ω) ≤ max C 0 * (1 + Partials19b.eNorm ω) ^ (-2 * y.2.2) :=
    (hCb y hy ω).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨?_, fun a => ?_⟩
  · have h2 := onePlus_rpow_le (s := 2 * βm - ε) (t := -2 * y.2.2) (by simp only [ε]; linarith)
      (by simp only [ε]; linarith) ω
    calc Real.exp (L y ω) ≤ max C 0 * (1 + ‖ω‖) ^ (-(2 * βm - ε)) :=
          hexp.trans (mul_le_mul_of_nonneg_left h2 (le_max_right _ _))
      _ ≤ max C 0 * K1 * (1 + ‖ω‖) ^ (-(2 * βm - ε)) := by
          have : 0 ≤ (1 + ‖ω‖) ^ (-(2 * βm - ε)) := by positivity
          have h0 := le_max_right C 0
          nlinarith [mul_nonneg h0 this]
  · set cc := 1 + 2 * |Real.log (1 / h)| with hcc
    have hc0 : 0 ≤ cc := by positivity
    obtain ⟨hw1, hw2, hw3⟩ := centLin_single_bound h a
    have hp := hpd y hy _ cc hw1 hw2 hw3 ω
    have hr1 : 1 ≤ (1 + Partials19b.eNorm ω) ^ ε := Real.one_le_rpow (by linarith) hε.le
    have hℓ := log_one_add_nsq_le_rpow hε ω
    have hK0 : 0 ≤ 1 + p * C1 + C1 := by positivity
    have hp' : |pd L y (centLin h (EuclideanSpace.single a 1)) ω| ≤ cc * K1 * (1 + Partials19b.eNorm ω) ^ ε := by
      refine hp.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      simp only [K1]
      nlinarith
    have h2 : (1 + Partials19b.eNorm ω) ^ (-2 * y.2.2) * (1 + Partials19b.eNorm ω) ^ ε ≤
        (1 + ‖ω‖) ^ (-(2 * βm - ε)) := by
      rw [← Real.rpow_add (by linarith)]
      exact onePlus_rpow_le (by simp only [ε]; linarith) (by linarith) ω
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (L y ω) * |pd L y _ ω|
        ≤ (max C 0 * (1 + Partials19b.eNorm ω) ^ (-2 * y.2.2)) * (cc * K1 * (1 + Partials19b.eNorm ω) ^ ε) :=
          mul_le_mul hexp hp' (abs_nonneg _) (by positivity)
      _ = max C 0 * K1 * cc * ((1 + Partials19b.eNorm ω) ^ (-2 * y.2.2) * (1 + Partials19b.eNorm ω) ^ ε) := by
          ring
      _ ≤ max C 0 * K1 * cc * (1 + ‖ω‖) ^ (-(2 * βm - ε)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The unclipped centred model** `F^c(·;ϑ^c) = f_{A_hϑ^c}` on `Θ'ₙ = A_h⁻¹U` (`ass:K`(i) on `U`). -/
noncomputable def centModelU {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) : P3FoldModelN (p + 2) r d where
  N := N
  ϑ0 := ofJet x₀
  η0 := η0
  Δ := Δ
  noise := noise
  h := h
  m := m
  Θ' n := {v | cent x₀.2.2 (h n) v ∈ U}
  fθ n v ω := Real.exp (L (cent x₀.2.2 (h n) v) ω)
  dθ n v a ω := Real.exp (L (cent x₀.2.2 (h n) v) ω) *
    pd L (cent x₀.2.2 (h n) v) (centLin (h n) (EuclideanSpace.single a 1)) ω
  B n := Classical.choose (Classical.choose_spec (centU_consts hK hF hU hx₀ hLS)) *
    (1 + 2 * |Real.log (1 / h n)|)
  s _ := Classical.choose (centU_consts hK hF hU hx₀ hLS)
  s_gt _ := (Classical.choose_spec (Classical.choose_spec (centU_consts hK hF hU hx₀ hLS))).1
  isOpen n := hU.preimage (continuous_cent _ _)
  mem0 n := by show cent x₀.2.2 (h n) (ofJet x₀) ∈ U; rw [cent_ofJet]; exact hx₀
  pos _ _ _ _ := Real.exp_pos _
  hi n v hv ω := by
    obtain ⟨-, hB0, hb⟩ := Classical.choose_spec (Classical.choose_spec (centU_consts hK hF hU hx₀ hLS))
    have h1 := (hb (h n) (hh n) _ hv ω).1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right hB0 (by have := abs_nonneg (Real.log (1 / h n)); linarith)
  dhi n v hv a ω := by
    obtain ⟨-, -, hb⟩ := Classical.choose_spec (Classical.choose_spec (centU_consts hK hF hU hx₀ hLS))
    exact (hb (h n) (hh n) _ hv ω).2 a
  hdiff n v hv a ω := by
    set y := cent x₀.2.2 (h n) v
    set w := centLin (h n) (EuclideanSpace.single a (1 : ℝ))
    have hy : y ∈ U := hv
    have hd : DifferentiableAt ℝ (fun z => L z ω) y :=
      ((hF.smooth ω).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have h1 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).exp
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simp only [Function.comp_apply, zero_smul, add_zero, pd_eq_fderiv hd]
    · simp only [Function.comp_apply]
      rw [cent_add_smul]
  fθ_meas n v hv := (hE.cont _ hv).measurable
  dθ_meas n a := by
    show Measurable fun ω => Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd L (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω
    simp only [cent_ofJet]
    set w := centLin (h n) (EuclideanSpace.single a (1 : ℝ))
    have e : (fun ω => pd L x₀ w ω) = fun ω => w.1 * pd L x₀ eTau ω + ∑ j, w.2.1 j * pd L x₀ (eTh j) ω +
        w.2.2 * pd L x₀ eBe ω := funext fun ω =>
      pd_eq_comb (((hF.smooth ω).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)) w
    obtain ⟨r0, r1, r2, r3⟩ := hF.regular
    have hc : Continuous (fun ω => pd L x₀ w ω) := by
      rw [e]
      exact ((continuous_const.mul r1.continuous).add (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (r2 j).continuous)).add (continuous_const.mul r3.continuous)
    exact ((Real.continuous_exp.comp r0.continuous).mul hc).measurable
  Δ_pos := hΔ
  hh := hh
  hh1 := hh1
  hm := hm

/-- **The two centred models agree on the clipping domain**: if `ϑ₀ + Δₙu ∈ cmTheta`, the unclipped and the clipped
model have the same density at `u`. -/
theorem centModelU_fuN_eq {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (n : ℕ) (u : P3Vec (p + 2))
    (hu : (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n u ∈ cmTheta d x₀ U (h n)) :
    (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).fuN n u =
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).fuN n u := by
  have hu' : (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).pt n u ∈
      (centModelU hE hF hU hx₀ hLS hK N η0 Δ noise h m hΔ hh hh1 hm).Θ' n := hu.1.1
  have hu2 : (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n u ∈
      (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n := hu
  unfold P3FoldModelN.fuN P3FoldModelN.ptS
  rw [ite_eq_left hu', ite_eq_left hu2]
  rfl

end MLEJets.Bridge
