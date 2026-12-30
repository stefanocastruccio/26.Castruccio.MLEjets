import MLEJets.AssFSup
import MLEJets.Bridge.Part3ElemInputs
import MLEJets.GridTaper.FoldGridHyp

/-!
# Assumption F(iii): from `gradNorm`/`pdw` to `HasFDerivAt` with sup-operator-norm bounds

Paper: `supp/part3.tex`, Section `sec:unknown` (Assumption `ass:F`(iii), Lemma `lem:symS`, Theorem `thm:infoS`).
`AssF.grad` bounds the Euclidean gradient `|∇_ω·|` (`gradNorm`, built from the partials `pdw`); the folding lemmas use
`HasFDerivAt` and the operator norm on `(Fin d → ℝ, ‖·‖_∞)`.
* `pdw_eq_fderiv`, `norm_fderiv_le_sqrt_mul_gradNorm`: `∂_{ω_i}F = F'(e_i)` and `‖F'‖ ≤ √d |∇F|`;
* `assF_grad_fderiv`: `‖∇log f₀‖ ≤ Aw₁`, `‖∇∂_{θ_j}log f₀‖ ≤ Aw_{γ_j}w₁`, `‖∇∂_βlog f₀‖ ≤ Aw₁` (sup norm);
* `hasFDerivAt_f0`: `∇f₀ = f₀∇log f₀`, `‖∇f₀‖ ≤ Aw₁f₀` (sup and Euclidean forms);
* `assEF_gridHyp`, `assEF_p3PcFactsHyp`: `GridHyp` and `P3PcFactsHyp` of `(f_{ϑ₀})_h` with `s = 2β₀`;
* `assEF_symS_theta`, `assEF_symS_beta`: `lem:symS` (values and gradients) for `s_j`, `s_β` at `ϑ₀`.
-/

namespace MLEJets.Partials19b

open Real

variable {d p : ℕ}

lemma pdw_eq_fderiv {F : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hF : DifferentiableAt ℝ F ω) (i : Fin d) :
    pdw F i ω = fderiv ℝ F ω (Pi.single i 1) := by
  unfold pdw
  have hl : HasDerivAt (fun t : ℝ => ω + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Fin d → ℝ)).const_add ω
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

lemma gradNorm_nonneg (F : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : 0 ≤ gradNorm F ω := Real.sqrt_nonneg _

/-- `‖F'(ω)‖ ≤ √d |∇F(ω)|`, operator norm for the sup norm on `Fin d → ℝ`. -/
lemma norm_fderiv_le_sqrt_mul_gradNorm {F : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hF : DifferentiableAt ℝ F ω) :
    ‖fderiv ℝ F ω‖ ≤ √d * gradNorm F ω := by
  set g : Fin d → ℝ := fun i => fderiv ℝ F ω (Pi.single i 1) with hg
  have hG : gradNorm F ω = √(∑ i, g i ^ 2) := by
    unfold gradNorm; simp_rw [pdw_eq_fderiv hF, hg]
  have hCS : ∑ i, |g i| ≤ √d * √(∑ i, g i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |g i|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul,
      sq_abs] at h
    have := Real.abs_le_sqrt h
    exact (le_abs_self _).trans this
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (gradNorm_nonneg _ _))
    fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have key : fderiv ℝ F ω v = ∑ i, v i * g i := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, hg]
  rw [key, Real.norm_eq_abs, hG]
  calc |∑ i, v i * g i| ≤ ∑ i, |v i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v‖ * |g i| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm v i) (abs_nonneg _)
    _ = ‖v‖ * ∑ i, |g i| := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * (√d * √(∑ i, g i ^ 2)) := mul_le_mul_of_nonneg_left hCS (norm_nonneg v)
    _ = _ := by ring

lemma eNorm_eq_norm_toLp (ω : Fin d → ℝ) :
    eNorm ω = ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold eNorm nsq; simp [Real.norm_eq_abs, sq_abs]

lemma differentiable_log_one_add_nsq : Differentiable ℝ fun ω : Fin d → ℝ => Real.log (1 + nsq ω) :=
  fun ω => ((contDiff_nsq (n := 1)).differentiable one_ne_zero ω |>.const_add 1).log
    (by linarith [nsq_nonneg ω])

lemma gradNorm_log_one_add_nsq_le (ω : Fin d → ℝ) :
    gradNorm (fun ω : Fin d → ℝ => Real.log (1 + nsq ω)) ω ≤ 8 * wEnv 1 ω := by
  have hpos : 0 < 1 + nsq ω := by linarith [nsq_nonneg ω]
  have hD : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + nsq ω)⁻¹ (nsq ω) := by
    simpa using ((hasDerivAt_id (nsq ω)).const_add 1).log hpos.ne'
  have e := gradNorm_radial (Φ := fun s : ℝ => Real.log (1 + s)) hD.differentiableAt (ω := ω)
  rw [e, hD.deriv, abs_of_pos (inv_pos.2 hpos)]
  have := mul_inv_le_wEnv_one (c := 1) one_pos ω
  rw [mul_comm (2 : ℝ), mul_assoc, mul_comm _ (eNorm ω)]
  linarith

/-- **Assumption F(iii) as operator-norm bounds** (sup norm), at the truth `x₀`. -/
theorem assF_grad_fderiv {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) : ∃ A, 0 ≤ A ∧ ∀ η,
      ‖fderiv ℝ (L x₀) η‖ ≤ A * wEnv 1 η ∧ ‖fderiv ℝ (L x₀) η‖ ≤ A * GaussianLean.wEnv 1 η ∧
      (∀ j, ‖fderiv ℝ (pd L x₀ (eTh j)) η‖ ≤ A * GaussianLean.wEnv (γ j) η * GaussianLean.wEnv 1 η) ∧
      ‖fderiv ℝ (pd L x₀ eBe) η‖ ≤ A * GaussianLean.wEnv 1 η := by
  obtain ⟨C, hC⟩ := hF.grad
  obtain ⟨hL, -, hT, hB⟩ := hF.regular
  have hsd := Real.sqrt_nonneg (d : ℝ)
  refine ⟨√d * (|C| + 8), by positivity, fun η => ?_⟩
  have hw1 := wEnvE_le_wEnv (d := d) zero_le_one η
  have hw1n := wEnv_nonneg 1 η
  have hA : √d * |C| ≤ √d * (|C| + 8) := mul_le_mul_of_nonneg_left (by linarith) hsd
  have hLb : ‖fderiv ℝ (L x₀) η‖ ≤ √d * (|C| + 8) * wEnv 1 η :=
    calc _ ≤ √d * gradNorm (L x₀) η := norm_fderiv_le_sqrt_mul_gradNorm (hL.differentiable one_ne_zero η)
      _ ≤ √d * (|C| * wEnv 1 η) :=
          mul_le_mul_of_nonneg_left (((hC η).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw1n)) hsd
      _ = √d * |C| * wEnv 1 η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hw1n
  refine ⟨hLb, hLb.trans (mul_le_mul_of_nonneg_left hw1 (by positivity)), fun j => ?_, ?_⟩
  · have hγ := (hF.order j).1
    have hwj := wEnvE_le_wEnv (d := d) hγ η
    calc _ ≤ √d * gradNorm (pd L x₀ (eTh j)) η :=
          norm_fderiv_le_sqrt_mul_gradNorm ((hT j).differentiable one_ne_zero η)
      _ ≤ √d * (|C| * (wEnv (γ j) η * wEnv 1 η)) :=
          mul_le_mul_of_nonneg_left (((hC η).2.1 j).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (wEnv_nonneg _ _) hw1n))) hsd
      _ ≤ √d * (|C| + 8) * (GaussianLean.wEnv (γ j) η * GaussianLean.wEnv 1 η) := by
          rw [← mul_assoc]
          exact mul_le_mul hA (mul_le_mul hwj hw1 hw1n (by unfold GaussianLean.wEnv; positivity))
            (mul_nonneg (wEnv_nonneg _ _) hw1n) (by positivity)
      _ = _ := by ring
  · set g := fun ω : Fin d → ℝ => Real.log (1 + nsq ω)
    have hbd : DifferentiableAt ℝ (pd L x₀ eBe) η := hB.differentiable one_ne_zero η
    have hgd : DifferentiableAt ℝ g η := differentiable_log_one_add_nsq η
    have hsum : DifferentiableAt ℝ (fun ω => pd L x₀ eBe ω + g ω) η := hbd.add hgd
    have e : fderiv ℝ (pd L x₀ eBe) η = fderiv ℝ (fun ω => pd L x₀ eBe ω + g ω) η - fderiv ℝ g η := by
      rw [show (fun ω => pd L x₀ eBe ω + g ω) = pd L x₀ eBe + g from rfl, fderiv_add hbd hgd]; abel
    rw [e]
    have h1 := norm_fderiv_le_sqrt_mul_gradNorm hsum
    have h2 := norm_fderiv_le_sqrt_mul_gradNorm hgd
    have h3 : gradNorm (fun ω => pd L x₀ eBe ω + g ω) η ≤ |C| * wEnv 1 η :=
      (hC η).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw1n)
    have h4 := gradNorm_log_one_add_nsq_le η
    calc _ ≤ ‖fderiv ℝ (fun ω => pd L x₀ eBe ω + g ω) η‖ + ‖fderiv ℝ g η‖ := norm_sub_le _ _
      _ ≤ √d * (|C| * wEnv 1 η) + √d * (8 * wEnv 1 η) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hsd)) (h2.trans (mul_le_mul_of_nonneg_left h4 hsd))
      _ = √d * (|C| + 8) * wEnv 1 η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw1 (by positivity)

/-- `∇f₀ = f₀ ∇log f₀`, with `‖∇f₀‖ ≤ Aw₁f₀` in the sup and the Euclidean form. -/
theorem hasFDerivAt_f0 {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) : ∃ A, 0 ≤ A ∧ ∀ η,
      HasFDerivAt (fun ω => Real.exp (L x₀ ω)) (Real.exp (L x₀ η) • fderiv ℝ (L x₀) η) η ∧
      ‖Real.exp (L x₀ η) • fderiv ℝ (L x₀) η‖ ≤ A * GaussianLean.wEnv 1 η * Real.exp (L x₀ η) ∧
      ‖Real.exp (L x₀ η) • fderiv ℝ (L x₀) η‖ ≤
        A * (1 + ‖(WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))‖)⁻¹ * Real.exp (L x₀ η) := by
  obtain ⟨A, hA, hb⟩ := assF_grad_fderiv hF
  refine ⟨A, hA, fun η => ⟨?_, ?_, ?_⟩⟩
  · exact ((hF.regular.1.differentiable one_ne_zero η).hasFDerivAt).exp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb η).2.1 (Real.exp_pos _).le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    have := (hb η).1
    rw [wEnv_one, eNorm_eq_norm_toLp] at this
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

lemma measurable_f0 {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) : Measurable fun ω => Real.exp (L x₀ ω) :=
  (hF.regular.1.continuous.rexp).measurable

/-- `GridHyp` of the folded truth `(f_{ϑ₀})_h` (`s = 2β₀`), from Assumption E. -/
theorem assEF_gridHyp {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) : ∃ CF c₀ C₀, GaussianLean.TaperGrid.GridHyp
      (fun h => GaussianLean.foldE (d := d) h fun ω => Real.exp (L x₀ ω)) x₀.2.2 CF c₀ C₀ := by
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have := GaussianLean.TaperGrid.gridHyp_foldE (d := d) hc (fun η => (hb η).1) (fun η => (hb η).2) hs
    (measurable_f0 hF)
  rw [show 2 * x₀.2.2 / 2 = x₀.2.2 by ring] at this
  exact ⟨_, _, _, this⟩

/-- `P3PcFactsHyp` of the folded truth `(f_{ϑ₀})_h` (`s = 2β₀`), from Assumptions E and F(iii). -/
theorem assEF_p3PcFactsHyp {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) : ∃ CF Cg, MLEJets.Bridge.P3PcFactsHyp
      (fun h => GaussianLean.foldE (d := d) h fun ω => Real.exp (L x₀ ω)) CF (2 * x₀.2.2) Cg := by
  obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  exact ⟨_, _, MLEJets.Bridge.p3PcFactsHyp_foldE_euclid (s := 2 * x₀.2.2) hc
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) hs hA (measurable_f0 hF)
    (fun η => (hg η).1) (fun η => (hg η).2.2)⟩

/-- **`lem:symS` for `s_j` at the truth** from Assumptions E, F: values and gradients off `Λ_h^*`. -/
theorem assEF_symS_theta {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hx₀ : x₀ ∈ U) (j : Fin p) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω, ω ∉ GaussianLean.dualLattice h →
      |GaussianLean.foldSum h (fun η => pd L x₀ (eTh j) η * Real.exp (L x₀ η)) ω /
          GaussianLean.foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤ K * GaussianLean.mEnv h (γ j) ω ∧
      ∃ L' : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun y => GaussianLean.foldSum h (fun η => pd L x₀ (eTh j) η * Real.exp (L x₀ η)) y /
          GaussianLean.foldSum h (fun η => Real.exp (L x₀ η)) y) L' ω ∧
        ‖L'‖ ≤ K * GaussianLean.mEnv h (γ j) ω * GaussianLean.mEnv h 1 ω := by
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  obtain ⟨A₁, hA₁, hv⟩ := assF_theta_sup hF
  obtain ⟨A₂, hA₂, hd⟩ := assF_grad_fderiv hF
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have hT := hF.regular.2.2.1 j
  exact GaussianLean.symS_theta (A := max A₁ A₂) (b' := fun η => fderiv ℝ (pd L x₀ (eTh j)) η) hc
    (fun η => (hb η).1) (fun η => (hb η).2) hs (le_max_of_le_left hA₁) hA (hF.order j).1
    (fun η _ => (hg η).1) (fun η _ => (hg η).2.1) (fun η _ => (hT.differentiable one_ne_zero η).hasFDerivAt)
    (fun η => (hv x₀ hx₀ j η).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by unfold GaussianLean.wEnv; positivity)))
    (fun η _ => ((hd η).2.2.1 j).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold GaussianLean.wEnv; positivity)))

/-- **`lem:symS` for `s_β` at the truth** from Assumptions E, F: `|s_β| ≤ KΛ̄_h`, `‖∇s_β‖ ≤ KΛ̄_hm₁` off `Λ_h^*`. -/
theorem assEF_symS_beta {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hx₀ : x₀ ∈ U) :
    ∃ K, 0 ≤ K ∧ ∀ h, 0 < h → h ≤ 1 → ∀ ω, ω ∉ GaussianLean.dualLattice h →
      |GaussianLean.foldSum h (fun η => (pd L x₀ eBe η + 2 * Real.log (1 / h)) * Real.exp (L x₀ η)) ω /
          GaussianLean.foldSum h (fun η => Real.exp (L x₀ η)) ω| ≤
        K * GaussianLean.LambdaBar h (GaussianLean.dualLattice h) ω ∧
      ∃ L' : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun y => GaussianLean.foldSum h
          (fun η => (pd L x₀ eBe η + 2 * Real.log (1 / h)) * Real.exp (L x₀ η)) y /
          GaussianLean.foldSum h (fun η => Real.exp (L x₀ η)) y) L' ω ∧
        ‖L'‖ ≤ K * GaussianLean.LambdaBar h (GaussianLean.dualLattice h) ω * GaussianLean.mEnv h 1 ω := by
  obtain ⟨c, C, hc, -, hb⟩ := assE_sup hE
  obtain ⟨A, hA, hg⟩ := hasFDerivAt_f0 hF
  obtain ⟨A₁, hA₁, hv⟩ := assF_beta_sup hF
  obtain ⟨A₂, hA₂, hd⟩ := assF_grad_fderiv hF
  have hs : (d : ℝ) < 2 * x₀.2.2 := by linarith [hE.decay]
  have hB := hF.regular.2.2.2
  exact GaussianLean.symS_beta (Cb := max A₁ A₂) (b' := fun η => fderiv ℝ (pd L x₀ eBe) η) hc
    (fun η => (hb η).1) (fun η => (hb η).2) hs hA (le_max_of_le_left hA₁)
    (fun η _ => (hg η).1) (fun η _ => (hg η).2.1) (fun η _ => (hB.differentiable one_ne_zero η).hasFDerivAt)
    (fun η => (hv x₀ hx₀ η).trans (le_max_left _ _))
    (fun η _ => ((hd η).2.2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold GaussianLean.wEnv; positivity)))

end MLEJets.Partials19b
