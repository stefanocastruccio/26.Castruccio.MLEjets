import MLEJets.Bridge.P2CNuisSigDer_52j

/-!
# `thm:part2`(c), joint ML over a compact nuisance set: `Σₙ(u,η)` is `C¹` in `(u,η)`

Continuation of `P2CNuisSigDer_52j`: the derivative field of `w = (u,η) ↦ Σₙ(u,η)ᵢₗ` is continuous (the continuity of
the derivative fields `hDc`, `hGc` asked by `L2Rep.tailHSBody_nuis_L4` / `chaosC1_nuis_L4`, at the level of `Σₙ`).

* `R52j.norm_cexpD_le_52j`: the pointwise domination `‖∂_wF(w,ω)‖ ≤ K(1+log(1+|ω|))(1+|ω|)^{-2b₋}`;
* `R52j.continuousOn_integral_cexpD_52j` (generic): `w ↦ ∫∂_wF(w,ω)dω` is continuous on `S`;
* `affSigDer_52j` (the derivative field of an entry of `Σₙ`), **`affSig_C1_52j`**: on
  `Ω = {(u,η) : Δ₁u₁ > −h, η ∈ O}` (`a` `C¹` on the open `O`), every entry of `Σₙ` has derivative `affSigDer_52j` at
  every point and `affSigDer_52j` is continuous on `Ω`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R52j

open MeasureTheory Filter Topology Set Metric MLEJets.NlBeta

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pointwise domination of `cexpD_52j`. -/
lemma norm_cexpD_le_52j {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc1 : ∀ ω, |c ω| ≤ 1) {T Bt A : V → ℝ}
    {T' Bt' : V →L[ℝ] ℝ} {A' : V → V →L[ℝ] ℝ} {w : V} {alo ahi blo bhi Tm Ka : ℝ} (halo : 0 < alo)
    (hAb : alo ≤ A w ∧ A w ≤ ahi) (hBb : blo ≤ Bt w ∧ Bt w ≤ bhi) (hblo0 : 0 ≤ blo) (hTb : T w ≤ Tm)
    (hKa : ‖A' w‖ ≤ Ka) (ω : EuclideanSpace ℝ (Fin d)) :
    ‖cexpD_52j c T Bt A T' Bt' A' w ω‖ ≤
      (Real.exp Tm * (min alo 1 / 2) ^ (-bhi) * (‖T'‖ + bhi * ((min alo 1 / 2)⁻¹ * Ka) +
        (|Real.log (min alo 1 / 2)| + |Real.log (max ahi 1)| + 2) * ‖Bt'‖)) *
        ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * blo))) := by
  set m := min alo 1 / 2 with hmdef
  have hm : 0 < m := by have := lt_min halo one_pos; positivity
  set Cl := |Real.log m| + |Real.log (max ahi 1)| + 2 with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  have hbhi : 0 ≤ bhi := hblo0.trans (hBb.1.trans hBb.2)
  have hKa0 : 0 ≤ Ka := (norm_nonneg _).trans hKa
  set E0 := Real.exp Tm * m ^ (-bhi) with hE0
  have hApos : 0 < A w := halo.trans_le hAb.1
  set x := ‖ω‖
  have hx : 0 ≤ x := norm_nonneg ω
  have hL0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have he : Real.exp (T w - Bt w * Real.log (A w + x ^ 2)) ≤ E0 * (1 + x) ^ (-(2 * blo)) :=
    exp_sub_mul_log_le_52j halo hAb.1 hTb hblo0 hBb hx
  have hlog := abs_log_sq_le_unif_52j halo hAb hx
  rw [← hmdef, ← hCl] at hlog
  have hBw : |Bt w| ≤ bhi := by
    rw [abs_le]; constructor <;> linarith [hBb.1, hBb.2]
  have hinv : (A w + x ^ 2)⁻¹ ≤ m⁻¹ := by
    have h1 := (sq_two_sided hApos x hx).1
    have : min alo 1 ≤ min (A w) 1 := min_le_min hAb.1 le_rfl
    have h2 : m ≤ A w + x ^ 2 := by
      simp only [hmdef]; nlinarith [sq_nonneg (1 + x)]
    exact inv_anti₀ hm h2
  have hinv0 : 0 ≤ (A w + x ^ 2)⁻¹ := by positivity
  have hin : ‖T' - (Bt w • ((A w + x ^ 2)⁻¹ • A' w) + Real.log (A w + x ^ 2) • Bt')‖ ≤
      (‖T'‖ + bhi * (m⁻¹ * Ka) + Cl * ‖Bt'‖) * (1 + Real.log (1 + x)) := by
    have hs1 := norm_sub_le T' (Bt w • ((A w + x ^ 2)⁻¹ • A' w) + Real.log (A w + x ^ 2) • Bt')
    have hs2 := norm_add_le (Bt w • ((A w + x ^ 2)⁻¹ • A' w)) (Real.log (A w + x ^ 2) • Bt')
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hinv0] at hs2
    have e1 : |Bt w| * ((A w + x ^ 2)⁻¹ * ‖A' w‖) ≤ bhi * (m⁻¹ * Ka) :=
      mul_le_mul hBw (mul_le_mul hinv hKa (norm_nonneg _) (inv_nonneg.2 hm.le)) (by positivity) hbhi
    have e2 : |Real.log (A w + x ^ 2)| * ‖Bt'‖ ≤ Cl * (1 + Real.log (1 + x)) * ‖Bt'‖ :=
      mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
    have hX : 0 ≤ ‖T'‖ + bhi * (m⁻¹ * Ka) := by positivity
    nlinarith [norm_nonneg Bt', norm_nonneg T', hs1, hs2]
  simp only [cexpD_52j]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc |c ω| * (Real.exp (T w - Bt w * Real.log (A w + x ^ 2)) *
        ‖T' - (Bt w • ((A w + x ^ 2)⁻¹ • A' w) + Real.log (A w + x ^ 2) • Bt')‖)
      ≤ 1 * ((E0 * (1 + x) ^ (-(2 * blo))) *
        ((‖T'‖ + bhi * (m⁻¹ * Ka) + Cl * ‖Bt'‖) * (1 + Real.log (1 + x)))) :=
        mul_le_mul (hc1 ω) (mul_le_mul he hin (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
    _ = _ := by rw [hE0]; ring

/-- **Continuity of the integrated derivative field** (dominated convergence, `continuousOn_of_dominated`). -/
theorem continuousOn_integral_cexpD_52j {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous c)
    (hc1 : ∀ ω, |c ω| ≤ 1) {T Bt A : V → ℝ} {T' Bt' : V →L[ℝ] ℝ} {A' : V → V →L[ℝ] ℝ} {S : Set V}
    (hTc : ContinuousOn T S) (hBc : ContinuousOn Bt S) (hAc : ContinuousOn A S) (hA'c : ContinuousOn A' S)
    {alo ahi blo bhi Tm Ka : ℝ} (halo : 0 < alo)
    (hAb : ∀ w ∈ S, alo ≤ A w ∧ A w ≤ ahi) (hBb : ∀ w ∈ S, blo ≤ Bt w ∧ Bt w ≤ bhi) (hblo : (d : ℝ) < 2 * blo)
    (hTb : ∀ w ∈ S, T w ≤ Tm) (hKa : ∀ w ∈ S, ‖A' w‖ ≤ Ka) :
    ContinuousOn (fun w => ∫ ω, cexpD_52j c T Bt A T' Bt' A' w ω) S := by
  have hblo0 : 0 ≤ blo := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hbi : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * blo))) := integrable_logPow_mul 1 hblo
  have hApos : ∀ w ∈ S, 0 < A w := fun w hw => halo.trans_le (hAb w hw).1
  refine continuousOn_of_dominated (bound := fun ω =>
      (Real.exp Tm * (min alo 1 / 2) ^ (-bhi) * (‖T'‖ + bhi * ((min alo 1 / 2)⁻¹ * Ka) +
        (|Real.log (min alo 1 / 2)| + |Real.log (max ahi 1)| + 2) * ‖Bt'‖)) *
        ((1 + Real.log (1 + ‖ω‖)) ^ 1 * (1 + ‖ω‖) ^ (-(2 * blo)))) ?_ ?_ (hbi.const_mul _) ?_
  · intro w hw
    have hp : ∀ ω : EuclideanSpace ℝ (Fin d), A w + ‖ω‖ ^ 2 ≠ 0 := fun ω => by
      have := hApos w hw; positivity
    have hY : Continuous fun ω : EuclideanSpace ℝ (Fin d) => A w + ‖ω‖ ^ 2 :=
      continuous_const.add (continuous_norm.pow 2)
    have hlg : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.log (A w + ‖ω‖ ^ 2) := hY.log hp
    have hi : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (A w + ‖ω‖ ^ 2)⁻¹ := hY.inv₀ hp
    have hi2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => (A w + ‖ω‖ ^ 2)⁻¹ • A' w :=
      hi.smul continuous_const
    have h1 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) :=
      hi2.const_smul (Bt w)
    have h2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.log (A w + ‖ω‖ ^ 2) • Bt' :=
      hlg.smul (continuous_const (y := Bt'))
    have h3 : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
        T' - (Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) + Real.log (A w + ‖ω‖ ^ 2) • Bt') :=
      (continuous_const (y := T')).sub (h1.add h2)
    have h4 : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul hlg))
    exact (hc.smul (h4.smul h3)).aestronglyMeasurable
  · intro w hw
    exact ae_of_all _ fun ω => norm_cexpD_le_52j hc1 halo (hAb w hw) (hBb w hw) hblo0 (hTb w hw) (hKa w hw) ω
  · refine ae_of_all _ fun ω => ?_
    have hp : ∀ w ∈ S, A w + ‖ω‖ ^ 2 ≠ 0 := fun w hw => by
      have := hApos w hw; positivity
    have hY : ContinuousOn (fun w => A w + ‖ω‖ ^ 2) S := hAc.add continuousOn_const
    have hlg : ContinuousOn (fun w => Real.log (A w + ‖ω‖ ^ 2)) S := hY.log hp
    have hi : ContinuousOn (fun w => (A w + ‖ω‖ ^ 2)⁻¹) S := hY.inv₀ hp
    have h1 : ContinuousOn (fun w => Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w)) S := hBc.smul (hi.smul hA'c)
    have h2 : ContinuousOn (fun w => Real.log (A w + ‖ω‖ ^ 2) • Bt') S := hlg.smul continuousOn_const
    have h3 : ContinuousOn (fun w => T' - (Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) +
        Real.log (A w + ‖ω‖ ^ 2) • Bt')) S := continuousOn_const.sub (h1.add h2)
    have h4 : ContinuousOn (fun w => Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2))) S :=
      Real.continuous_exp.comp_continuousOn (hTc.sub (hBc.mul hlg))
    have h5 : ContinuousOn (fun w => Real.exp (T w - Bt w * Real.log (A w + ‖ω‖ ^ 2)) •
        (T' - (Bt w • ((A w + ‖ω‖ ^ 2)⁻¹ • A' w) + Real.log (A w + ‖ω‖ ^ 2) • Bt'))) S := h4.smul h3
    exact h5.const_smul (c ω)

end MLEJets.Bridge.R52j

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open scoped InnerProductSpace

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The derivative field of the entry `(i,l)` of `Σₙ(u,η)`** for the (c) model (`affSig_hasFDerivAt_uη_52j`). -/
def affSigDer_52j (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (Da : P2Vec r → P2Vec r →L[ℝ] ℝ) (n : ℕ) (i l : Fin (K n)) (z : (Fin (2 + 1) → ℝ) × P2Vec r) :
    ((Fin (2 + 1) → ℝ) × P2Vec r) →L[ℝ] ℝ :=
  (∫ ω, cexpD_52j (fun ω => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ)
      (affT_52j τ0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
      (affB_52j (β0 := β0) ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
      (fun w => a w.2) (affT'_52j L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
      (affB'_52j ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n)
      (fun w => (Da w.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) z ω) +
    (σ0sq * Real.exp ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * z.1 2 / σ0sq) *
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 / σ0sq) *
      (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l) •
      (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r))

set_option maxHeartbeats 4000000 in
/-- **`Σₙ(u,η)` is `C¹` jointly in `(u,η)`** for the (c) model, on `Ω = {(u,η) : Δ₁u₁ > −h, η ∈ O}` with `a` `C¹` on
the open `O` (on the near region `|Δ₁u₁| < 2/Lₙ < h`, so `Ω ⊇ near × O`): every entry has derivative
`affSigDer_52j` at every point of `Ω`, and `affSigDer_52j` is continuous on `Ω`. -/
theorem affSig_C1_52j (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K)
    (w : ℝ → ℝ) (Cn : ℝ) (n : ℕ) (i l : Fin (K n)) {O : Set (P2Vec r)}
    (hO : IsOpen O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ} (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η)
    (hDac : ContinuousOn Da O) :
    let Ω := {z : (Fin (2 + 1) → ℝ) × P2Vec r |
      -Wq.h < (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1 ∧ z.2 ∈ O}
    (∀ z ∈ Ω, HasFDerivAt (fun z : (Fin (2 + 1) → ℝ) × P2Vec r =>
        (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 z.2 i l)
      (affSigDer_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n i l z) z) ∧
    ContinuousOn (affSigDer_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq Da n i l) Ω := by
  intro Ω
  refine ⟨fun z hz => affSig_hasFDerivAt_uη_52j a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n i l hO hz.2 hDa
    hDac hz.1, ?_⟩
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hβm0 : 0 < βm := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hTc : Continuous (affT_52j (r := r) τ0 L Δ n) := by
    unfold affT_52j; fun_prop
  have hBc : Continuous (affB_52j (r := r) (β0 := β0) Δ n) := by
    unfold affB_52j; fun_prop
  have hΩo : IsOpen Ω := by
    have h1 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | -Wq.h < Δ n 1 * z.1 1} :=
      isOpen_lt continuous_const (by fun_prop)
    exact h1.inter (hO.preimage continuous_snd)
  refine fun z0 hz0 => ContinuousAt.continuousWithinAt ?_
  obtain ⟨u0, η'⟩ := z0
  have hη' : η' ∈ O := hz0.2
  have hu0 : -Wq.h < Δ n 1 * u0 1 := hz0.1
  -- the local set (as in `affSig_hasFDerivAt_uη_52j`)
  set γ := (Δ n 1 * u0 1 + Wq.h) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set A1 := a η' with hA1
  have hA10 : 0 < A1 := ha η'
  have haCt : ContinuousAt a η' := (hDa η' hη').continuousAt
  obtain ⟨δ1, hδ1, hδ1a⟩ := Metric.continuousAt_iff.1 haCt (A1 / 2) (by linarith)
  obtain ⟨δ2, hδ2, hδ2a⟩ := Metric.continuousOn_iff.1 hDac η' hη' 1 one_pos
  set δ := min δ1 δ2 with hδ
  have hδ0 : 0 < δ := lt_min hδ1 hδ2
  set Tm := affT_52j τ0 L Δ n (u0, η') + 1
  set S : Set ((Fin (2 + 1) → ℝ) × P2Vec r) := {z | z.2 ∈ ball η' δ ∩ O ∧
    -Wq.h + γ < Δ n 1 * z.1 1 ∧ Δ n 1 * z.1 1 < Δ n 1 * u0 1 + 1 ∧ affT_52j τ0 L Δ n z < Tm} with hSdef
  have hSo : IsOpen S := by
    have h1 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | -Wq.h + γ < Δ n 1 * z.1 1} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | Δ n 1 * z.1 1 < Δ n 1 * u0 1 + 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {z : (Fin (2 + 1) → ℝ) × P2Vec r | affT_52j τ0 L Δ n z < Tm} :=
      isOpen_lt hTc continuous_const
    exact ((isOpen_ball.inter hO).preimage continuous_snd).inter (h1.inter (h2.inter h3))
  have hw0S : (u0, η') ∈ S := by
    refine ⟨⟨mem_ball_self hδ0, hη'⟩, ?_, ?_, ?_⟩
    · show -Wq.h + γ < Δ n 1 * u0 1
      rw [hγ]; linarith
    · show Δ n 1 * u0 1 < Δ n 1 * u0 1 + 1
      linarith
    · show affT_52j τ0 L Δ n (u0, η') < affT_52j τ0 L Δ n (u0, η') + 1
      linarith
  have hS : S ∈ 𝓝 (u0, η') := hSo.mem_nhds hw0S
  have hAb : ∀ z ∈ S, A1 / 2 ≤ a z.2 ∧ a z.2 ≤ 3 * A1 / 2 := fun z hz => by
    have h := hδ1a (lt_of_lt_of_le (mem_ball.1 hz.1.1) (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hKa : ∀ z ∈ S, ‖(Da z.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))‖ ≤ ‖Da η'‖ + 1 :=
    fun z hz => by
    have h := hδ2a z.2 hz.1.2 (lt_of_lt_of_le (mem_ball.1 hz.1.1) (min_le_right _ _))
    rw [dist_eq_norm] at h
    calc ‖(Da z.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))‖
        ≤ ‖Da z.2‖ * ‖ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Da z.2‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ _ _) (norm_nonneg _)
      _ ≤ ‖Da η'‖ + 1 := by
          rw [mul_one]
          have := norm_sub_norm_le (Da z.2) (Da η')
          linarith
  have hBb : ∀ z ∈ S, β0 - Wq.h + γ ≤ affB_52j (β0 := β0) Δ n z ∧
      affB_52j (β0 := β0) Δ n z ≤ β0 + (Δ n 1 * u0 1 + 1) := fun z hz => by
    simp only [affB_52j]
    constructor <;> linarith [hz.2.1, hz.2.2.1]
  have hblo : (d : ℝ) < 2 * (β0 - Wq.h + γ) := by
    have := Wq.lt
    linarith
  have hTb : ∀ z ∈ S, affT_52j τ0 L Δ n z ≤ Tm := fun z hz => hz.2.2.2.le
  have hSO : MapsTo (Prod.snd : (Fin (2 + 1) → ℝ) × P2Vec r → P2Vec r) S O := fun z hz => hz.1.2
  have hAc : ContinuousOn (fun z : (Fin (2 + 1) → ℝ) × P2Vec r => a z.2) S := fun z hz =>
    ((hDa z.2 hz.1.2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  have hA'c : ContinuousOn (fun z : (Fin (2 + 1) → ℝ) × P2Vec r =>
      (Da z.2).comp (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) S :=
    (hDac.comp (continuous_snd (X := Fin (2 + 1) → ℝ) (Y := P2Vec r)).continuousOn hSO).clm_comp continuousOn_const
  have hc : Continuous fun ω : EuclideanSpace ℝ (Fin d) => Real.cos ⟪ω, xd n i - xd n l⟫_ℝ := by fun_prop
  have hI := continuousOn_integral_cexpD_52j (T' := affT'_52j L Δ n) (Bt' := affB'_52j Δ n) hc
    (fun ω => Real.abs_cos_le_one _) hTc.continuousOn hBc.continuousOn hAc hA'c
    (by linarith : (0 : ℝ) < A1 / 2) hAb hBb hblo hTb hKa
  have hN : ContinuousOn (fun z : (Fin (2 + 1) → ℝ) × P2Vec r =>
      (σ0sq * Real.exp (Δ n 2 * z.1 2 / σ0sq) * (Δ n 2 / σ0sq) * (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l) •
        (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (P2Vec r))) S := by
    have hcs : Continuous fun z : (Fin (2 + 1) → ℝ) × P2Vec r =>
        σ0sq * Real.exp (Δ n 2 * z.1 2 / σ0sq) * (Δ n 2 / σ0sq) * (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) i l := by
      fun_prop
    exact hcs.continuousOn.smul continuousOn_const
  exact (hI.add hN).continuousAt hS

end MLEJets.NlBetaW
