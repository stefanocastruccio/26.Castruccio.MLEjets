import MLEJets.Bridge.FoldWithin_57a
import MLEJets.Bridge.PcSymbNuis_56a

/-!
# First and second derivatives of `z ↦ (e^{ℓ_z})_h(ω)` within a convex set (58a)
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Filter Topology GaussianLean GaussianLean.Skeleton MLEJets.Partials19b

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Domination of `e^{ℓ_z}Λ_h²` along the aliases of `ω`, near a point of decay, `z` in a convex set. -/
theorem fold_exp_dom_58a {s : Set V} (hs : Convex ℝ s) {ℓ : V → (Fin d → ℝ) → ℝ} {h A C b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hA : 0 ≤ A) (hb : (d : ℝ) < b) {z₀ : V} (hz₀ : z₀ ∈ s) (hdec : ∀ η, Real.exp (ℓ z₀ η) ≤ C * (1 + ‖η‖) ^ (-b))
    (hd : ∀ z ∈ s, ∀ η, DifferentiableAt ℝ (fun z => ℓ z η) z)
    (hb1 : ∀ z ∈ s, ∀ η, ‖fderiv ℝ (fun z => ℓ z η) z‖ ≤ A * lamH h η) (ω : Fin d → ℝ) :
    ∃ ρ > 0, ∃ u : (Fin d → ℤ) → ℝ, Summable u ∧ ∀ q, ∀ z ∈ s ∩ Metric.ball z₀ ρ,
      Real.exp (ℓ z (ω + (2 * π / h) • intVec q)) * lamH h (ω + (2 * π / h) • intVec q) ^ 2 ≤ u q := by
  set ε := (b - d) / 4 with hεd
  have hε : 0 < ε := by simp only [ε]; linarith
  have hC0 : 0 ≤ C := by
    have := (Real.exp_pos _).le.trans (hdec 0); simpa using this
  obtain ⟨B, hB, hdom⟩ := lam_dom_56a (d := d) (s := b) (e := ε) hh hh1 hε hε.le 2
  have hbd : (d : ℝ) < b - ((2 : ℕ) * ε + ε) := by push_cast; simp only [ε]; linarith
  refine ⟨ε / (A + 1), by positivity, _, (summable_alias_57a hbd hh hh1 ω).mul_left (C * B), fun q z hz => ?_⟩
  set η := ω + (2 * π / h) • intVec q
  have hl := one_le_lamH h η
  have hmv : |ℓ z η - ℓ z₀ η| ≤ A * lamH h η * ‖z - z₀‖ := by
    rw [← Real.norm_eq_abs]
    exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun e he => (hd e he η).hasFDerivAt.hasFDerivWithinAt)
      (fun e he => hb1 e he η) hz₀ hz.1
  have h3 : ‖z - z₀‖ ≤ ε / (A + 1) := (mem_ball_iff_norm.1 hz.2).le
  rw [le_div_iff₀ (by positivity)] at h3
  have h2 : A * lamH h η * ‖z - z₀‖ ≤ ε * lamH h η := by
    have : A * ‖z - z₀‖ ≤ ε := by nlinarith [norm_nonneg (z - z₀)]
    calc A * lamH h η * ‖z - z₀‖ = (A * ‖z - z₀‖) * lamH h η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have h4 : Real.exp (ℓ z η) ≤ Real.exp (ε * lamH h η) * Real.exp (ℓ z₀ η) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith [(abs_le.1 hmv).2]
  calc Real.exp (ℓ z η) * lamH h η ^ 2 ≤ (Real.exp (ε * lamH h η) * (C * (1 + ‖η‖) ^ (-b))) * lamH h η ^ 2 :=
        mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left (hdec η) (Real.exp_pos _).le)) (by positivity)
    _ = C * (lamH h η ^ 2 * Real.exp (ε * lamH h η) * (1 + ‖η‖) ^ (-b)) := by ring
    _ ≤ C * (B * (1 + ‖η‖) ^ (-(b - ((2 : ℕ) * ε + ε)))) := mul_le_mul_of_nonneg_left (hdom η) hC0
    _ = _ := by ring

/-- First derivative within `s`, near `z₀`. -/
theorem fold_exp_first_58a {s : Set V} (hs : Convex ℝ s) {ℓ : V → (Fin d → ℝ) → ℝ} {h A C b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hA : 0 ≤ A) (hb : (d : ℝ) < b) {z₀ : V} (hz₀ : z₀ ∈ s) (hdec : ∀ η, Real.exp (ℓ z₀ η) ≤ C * (1 + ‖η‖) ^ (-b))
    (hd : ∀ z ∈ s, ∀ η, DifferentiableAt ℝ (fun z => ℓ z η) z)
    (hb1 : ∀ z ∈ s, ∀ η, ‖fderiv ℝ (fun z => ℓ z η) z‖ ≤ A * lamH h η) (ω : Fin d → ℝ) :
    ∃ ρ > 0, ∀ z ∈ s ∩ Metric.ball z₀ ρ,
      Summable (fun q : Fin d → ℤ => fderiv ℝ (fun z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q))) z) ∧
      HasFDerivWithinAt (fun z => foldSum h (fun η => Real.exp (ℓ z η)) ω)
        (∑' q : Fin d → ℤ, fderiv ℝ (fun z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q))) z) (s ∩ Metric.ball z₀ ρ) z := by
  obtain ⟨ρ, hρ, u, hu, hdom⟩ := fold_exp_dom_58a hs hh hh1 hA hb hz₀ hdec hd hb1 ω
  have hB0 : ∀ q, ∀ z ∈ s ∩ Metric.ball z₀ ρ, ‖Real.exp (ℓ z (ω + (2 * π / h) • intVec q))‖ ≤ (1 + A) * u q := fun q z hz => by
    have hl := one_le_lamH h (ω + (2 * π / h) • intVec q)
    have hE := Real.exp_pos (ℓ z (ω + (2 * π / h) • intVec q))
    have hdq := hdom q z hz
    rw [Real.norm_of_nonneg hE.le]
    have h1 := le_mul_of_one_le_right hE.le (one_le_pow₀ hl (n := 2))
    have h2 := h1.trans hdq
    nlinarith [hE.le.trans h2]
  have hB1 : ∀ q, ∀ z ∈ s ∩ Metric.ball z₀ ρ,
      ‖fderiv ℝ (fun z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q))) z‖ ≤ (1 + A) * u q := fun q z hz => by
    have hl := one_le_lamH h (ω + (2 * π / h) • intVec q)
    have hE := Real.exp_pos (ℓ z (ω + (2 * π / h) • intVec q))
    have hdq := hdom q z hz
    have hl2 : lamH h (ω + (2 * π / h) • intVec q) ≤ lamH h (ω + (2 * π / h) • intVec q) ^ 2 := by nlinarith
    rw [(hd z hz.1 _).hasFDerivAt.exp.fderiv, norm_smul, Real.norm_of_nonneg hE.le]
    have h1 := mul_le_mul_of_nonneg_left (hb1 z hz.1 (ω + (2 * π / h) • intVec q)) hE.le
    have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl2 hE.le).trans hdq) hA
    have h2 : 0 ≤ u q := le_trans (by positivity) hdq
    nlinarith
  exact ⟨ρ, hρ, fun z hz => ⟨Summable.of_norm_bounded (hu.mul_left (1 + A)) fun q => hB1 q z hz,
    hasFDerivWithinAt_tsum_57a (hs.inter (convex_ball z₀ ρ)) (hu.mul_left (1 + A))
      (fun q z hz => (hd z hz.1 _).exp.hasFDerivAt.hasFDerivWithinAt) hB0 hB1 hz⟩⟩

lemma continuousOn_tsum_58a {ι X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [CompleteSpace W] {s : Set X}
    {F2 : ι → X → W} {u : ι → ℝ} (hu : Summable u)
    (hc : ∀ i, ContinuousOn (F2 i) s) (hb : ∀ i, ∀ z ∈ s, ‖F2 i z‖ ≤ u i) : ContinuousOn (fun z => ∑' i, F2 i z) s :=
  continuousOn_tsum hc hu hb

set_option maxHeartbeats 800000 in
/-- Second derivative within `s`, near `z₀`, with continuity. -/
theorem fold_exp_fields_58a {s O : Set V} (hs : Convex ℝ s) (hO : IsOpen O) (hsO : s ⊆ O) {ℓ : V → (Fin d → ℝ) → ℝ}
    (hℓ : ∀ η, ContDiffOn ℝ 2 (fun z => ℓ z η) O) {h A C b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hA : 0 ≤ A) (hb : (d : ℝ) < b) {z₀ : V} (hz₀ : z₀ ∈ s) (hdec : ∀ η, Real.exp (ℓ z₀ η) ≤ C * (1 + ‖η‖) ^ (-b))
    (hb1 : ∀ z ∈ s, ∀ η, ‖fderiv ℝ (fun z => ℓ z η) z‖ ≤ A * lamH h η)
    (hb2 : ∀ z ∈ s, ∀ η, ‖fderiv ℝ (fderiv ℝ fun z => ℓ z η) z‖ ≤ A * lamH h η ^ 2) (ω : Fin d → ℝ) :
    ∃ ρ > 0, (∀ z ∈ s ∩ Metric.ball z₀ ρ, HasFDerivWithinAt
        (fun z => ∑' q : Fin d → ℤ, fderiv ℝ (fun z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q))) z)
        (∑' q : Fin d → ℤ, fderiv ℝ (fderiv ℝ (fun z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q)))) z)
        (s ∩ Metric.ball z₀ ρ) z) ∧
      ContinuousOn (fun z => ∑' q : Fin d → ℤ, fderiv ℝ (fderiv ℝ (fun z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q)))) z)
        (s ∩ Metric.ball z₀ ρ) := by
  have hd : ∀ z ∈ s, ∀ η, DifferentiableAt ℝ (fun z => ℓ z η) z := fun z hz η =>
    ((hℓ η).contDiffAt (hO.mem_nhds (hsO hz))).differentiableAt (by norm_num)
  obtain ⟨ρ, hρ, u, hu, hdom⟩ := fold_exp_dom_58a hs hh hh1 hA hb hz₀ hdec hd hb1 ω
  set f : (Fin d → ℤ) → V → ℝ := fun q z => Real.exp (ℓ z (ω + (2 * π / h) • intVec q))
  have hf : ∀ q, ContDiffOn ℝ 2 (f q) O := fun q => (hℓ _).exp
  have hf1 : ∀ q, ContDiffOn ℝ 1 (fderiv ℝ (f q)) O := fun q =>
    ContDiffOn.fderiv_of_isOpen (m := 1) (n := 2) (hf q) hO (by rw [one_add_one_eq_two])
  have hf2 : ∀ q, ContinuousOn (fderiv ℝ (fderiv ℝ (f q))) O := fun q =>
    (hf1 q).continuousOn_fderiv_of_isOpen hO le_rfl
  have hB : ∀ q, ∀ z ∈ s ∩ Metric.ball z₀ ρ, ‖fderiv ℝ (f q) z‖ ≤ (A + A * A) * u q ∧
      ‖fderiv ℝ (fderiv ℝ (f q)) z‖ ≤ (A + A * A) * u q := fun q z hz => by
    have hzs := hz.1
    set η := ω + (2 * π / h) • intVec q
    have hl := one_le_lamH h η
    have hE := Real.exp_pos (ℓ z η)
    have hdq := hdom q z hz
    have hl2 : lamH h η ≤ lamH h η ^ 2 := by nlinarith
    have hAA : 0 ≤ A * A := mul_nonneg hA hA
    have hbig : ∀ t : ℝ, t ≤ (A + A * A) * lamH h η ^ 2 → t * Real.exp (ℓ z η) ≤ (A + A * A) * u q := fun t ht =>
      calc t * Real.exp (ℓ z η) ≤ (A + A * A) * lamH h η ^ 2 * Real.exp (ℓ z η) := mul_le_mul_of_nonneg_right ht hE.le
        _ = (A + A * A) * (Real.exp (ℓ z η) * lamH h η ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdq (by positivity)
    refine ⟨?_, ?_⟩
    · show ‖fderiv ℝ (fun z => Real.exp (ℓ z η)) z‖ ≤ _
      rw [(hd z hzs η).hasFDerivAt.exp.fderiv, norm_smul, Real.norm_of_nonneg hE.le, mul_comm]
      refine hbig _ ((hb1 z hzs η).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left hl2 hA, mul_nonneg hAA (sq_nonneg (lamH h η))]
    · refine (second_pt_56a hO (hℓ η) (hsO hzs) (hb2 z hzs η) (hb1 z hzs η)).trans (hbig _ (le_of_eq ?_))
      ring
  refine ⟨ρ, hρ, fun z hz => ?_, ?_⟩
  · exact hasFDerivWithinAt_tsum_57a (W := V →L[ℝ] ℝ) (g := fun q => fderiv ℝ (f q))
      (g' := fun q => fderiv ℝ (fderiv ℝ (f q))) (hs.inter (convex_ball z₀ ρ)) (hu.mul_left (A + A * A))
      (fun q z hz => (((hf1 q).contDiffAt (hO.mem_nhds (hsO hz.1))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun q z hz => (hB q z hz).1) (fun q z hz => (hB q z hz).2) hz
  · exact continuousOn_tsum_58a (W := V →L[ℝ] V →L[ℝ] ℝ) (F2 := fun q => fderiv ℝ (fderiv ℝ (f q))) (hu.mul_left (A + A * A))
      (fun q => (hf2 q).mono fun z hz => hsO hz.1) (fun q z hz => (hB q z hz).2)

/-- `C²` within `s` from the two derivative fields. -/
theorem contDiffWithinAt_two_58a {s : Set V} {F : V → ℝ} {F1 : V → V →L[ℝ] ℝ} {F2 : V → V →L[ℝ] V →L[ℝ] ℝ} {z₀ : V} (hz₀ : z₀ ∈ s)
    (h1 : ∀ z ∈ s, HasFDerivWithinAt F (F1 z) s z) (h2 : ∀ z ∈ s, HasFDerivWithinAt F1 (F2 z) s z) (hc : ContinuousOn F2 s) :
    ContDiffWithinAt ℝ 2 F s z₀ := by
  have hins : insert z₀ s = s := Set.insert_eq_of_mem hz₀
  have h0 : ContDiffWithinAt ℝ ((0 : ℕ) : WithTop ℕ∞) F2 s z₀ := by
    rw [Nat.cast_zero]; exact (contDiffOn_zero.2 hc) z₀ hz₀
  have hC1 : ContDiffWithinAt ℝ (((0 : ℕ) : WithTop ℕ∞) + 1) F1 s z₀ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).2 ⟨s, by rw [hins]; exact self_mem_nhdsWithin, by simp, F2, h2, h0⟩
  have hC1' : ContDiffWithinAt ℝ ((1 : ℕ) : WithTop ℕ∞) F1 s z₀ := by simpa using hC1
  have hC2 : ContDiffWithinAt ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) F s z₀ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).2 ⟨s, by rw [hins]; exact self_mem_nhdsWithin, by simp, F1, h1, hC1'⟩
  rwa [Nat.cast_one, one_add_one_eq_two] at hC2

end MLEJets.Bridge
