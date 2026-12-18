import MLEJets.Bridge.P3PcInfoLowerEnv

/-!
# Part 3: `lem:pc-info` from D7 with a general envelope

`tendsto_info_of_inputE`: for a model whose information at `θ₀` is the trace form
`I_{ab} = ½tr(Σ⁻¹Σ'_aΣ⁻¹Σ'_b)` (`P3IsCovAt`), the Whittle matrix `J_h = (c_D/2)∫_{C_h}s sᵀ` (`p3Jmat`), the norming
`Δ_h = diag(J_h)^{-1/2}`, `s_a ∈ L²(C_h)`, an envelope family with `sup_ω Δ_{aa}Me_a → 0` (condition (e3) of the
envelope system) and D7 with that envelope (`P3PcInfoInputE`) give `Δ_h(I_h - J_h)Δ_h → 0`
(the proof of `hypPcInfo_of_link`, with `m_{γ_a}` replaced by `Me_a`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix

set_option linter.unusedSectionVars false

variable {q d : ℕ} {h : ℕ → ℝ} {S : ℕ → Fin q → (Fin d → ℝ) → ℝ} {cD : ℝ}

/-- The Whittle information `J_h = (c_D/2)∫_{C_h} s sᵀ`. -/
noncomputable def p3JmatS (h : ℕ → ℝ) (S : ℕ → Fin q → (Fin d → ℝ) → ℝ) (cD : ℝ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n b ω

/-- Cauchy–Schwarz with the norming `Δ_h = diag(J_h)^{-1/2}`: `c_D W_n(Δu) ≤ 2q|u|²`. -/
lemma cD_p3SymSq_le_of_norm {Δ : ℕ → Fin q → ℝ} (hcD : 0 < cD)
    (hm : ∀ n a, MemLp (S n a) 2 (volume.restrict (gridCube (d := d) (h n) 0)))
    (hnorm : ∀ n a, 0 < cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω ∧
      Δ n a = (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω) ^ (-(1 : ℝ) / 2))
    (n : ℕ) (u : Fin q → ℝ) :
    cD * p3SymSqS h S n (fun a => Δ n a * u a) ≤ 2 * q * ∑ a, u a ^ 2 := by
  set μ := volume.restrict (gridCube (d := d) (h n) 0)
  set v : Fin q → ℝ := fun a => Δ n a * u a
  have hm := hm n
  have hss : ∀ a, Integrable (fun ω => S n a ω * S n a ω) μ :=
    fun a => (hm a).integrable_mul (hm a)
  -- the norming
  have hΔJ : ∀ a, Δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω =
      2 / cD := by
    intro a
    obtain ⟨hJ, hΔ⟩ := hnorm n a
    have h2 : Δ n a ^ 2 = (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω)⁻¹ := by
      rw [hΔ, ← rpow_natCast, ← rpow_mul hJ.le, show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, rpow_neg_one]
    have h3 : Δ n a ^ 2 * (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω) = 1 := by
      rw [h2]; exact inv_mul_cancel₀ hJ.ne'
    rw [eq_div_iff hcD.ne']
    linear_combination 2 * h3
  have hsumL : MemLp (fun ω => ∑ a, v a * S n a ω) 2 μ :=
    memLp_finsetSum _ fun a _ => (hm a).const_mul (v a)
  have hpt : ∀ ω, (∑ a, v a * S n a ω) ^ 2 ≤
      (q : ℝ) * ∑ a, v a ^ 2 * (S n a ω * S n a ω) := by
    intro ω
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => v a * S n a ω)
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have h1 : p3SymSqS h S n v ≤ ∫ ω in gridCube (d := d) (h n) 0,
      (q : ℝ) * ∑ a, v a ^ 2 * (S n a ω * S n a ω) :=
    integral_mono hsumL.integrable_sq
      ((integrable_finsetSum _ fun a _ => (hss a).const_mul _).const_mul _) hpt
  rw [integral_const_mul, integral_finsetSum _ fun a _ => (hss a).const_mul _] at h1
  simp only [integral_const_mul] at h1
  have h4 : ∑ a, v a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω =
      (∑ a, u a ^ 2) * (2 / cD) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hΔJ a]; simp only [v]; ring
  rw [h4] at h1
  calc cD * p3SymSqS h S n v ≤ cD * ((q : ℝ) * ((∑ a, u a ^ 2) * (2 / cD))) :=
        mul_le_mul_of_nonneg_left h1 hcD.le
    _ = 2 * q * ∑ a, u a ^ 2 := by field_simp

/-- **`lem:pc-info` with a general envelope**: `Δ_h(I_h - J_h)Δ_h → 0` from D7 (`P3PcInfoInputE`). -/
theorem tendsto_info_of_inputE {r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig) (hcD : 0 < cD)
    (hm : ∀ n a, MemLp (S n a) 2 (volume.restrict (gridCube (d := d) (h n) 0)))
    (hnorm : ∀ n a, 0 < cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω ∧
      M.Δ n a = (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, S n a ω * S n a ω) ^ (-(1 : ℝ) / 2))
    {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ}
    (he3 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ a, ∀ ω : Fin d → ℝ, M.Δ n a * Me n a ω ≤ δ)
    (hI : P3PcInfoInputE h S Me M.Δ Sig dSig cD) :
    Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 M.η0 - p3JmatS h S cD n)) atTop (𝓝 0) := by
  apply tendsto_zero_of_quad_tendsto
  · intro n i j
    rw [P3norm_apply, P3norm_apply, Matrix.sub_apply, Matrix.sub_apply, hc.Info_eq, of_apply, of_apply, p3JmatS, of_apply, of_apply]
    have e1 : ((Sig n 0)⁻¹ * dSig n i * (Sig n 0)⁻¹ * dSig n j).trace =
        ((Sig n 0)⁻¹ * dSig n j * (Sig n 0)⁻¹ * dSig n i).trace := by
      rw [Matrix.mul_assoc _ (Sig n 0)⁻¹ (dSig n j), Matrix.mul_assoc _ (Sig n 0)⁻¹ (dSig n i), trace_mul_comm]
    have e2 : ∫ ω in gridCube (d := d) (h n) 0, S n i ω * S n j ω =
        ∫ ω in gridCube (d := d) (h n) 0, S n j ω * S n i ω := by
      congr 1; ext ω; ring
    rw [e1, e2]; ring
  intro u
  set Q := ∑ a, u a ^ 2
  set Su := ∑ a, |u a|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hS : 0 ≤ Su := Finset.sum_nonneg fun a _ => abs_nonneg _
  -- the quadratic form is `(T - c_D W)/2`
  have hq : ∀ n, u ⬝ᵥ (P3norm (M.Δ n) (M.Info n 0 M.η0 - p3JmatS h S cD n) *ᵥ u) =
      (p3TrV Sig dSig n (fun a => M.Δ n a * u a) - cD * p3SymSqS h S n (fun a => M.Δ n a * u a)) / 2 := by
    intro n
    rw [quad_P3norm, p3TrV_expand, p3SymSqS_expand (hm n), hc.Info_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.sub_apply, of_apply, p3JmatS, of_apply]; ring
  simp only [hq]
  rw [show (0 : ℝ) = 0 / 2 by norm_num]
  refine Tendsto.div_const ?_ 2
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε := η / (4 * (2 * q * Q + Q + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := hI ε hε
  set C' := |C|
  have hC' : 0 ≤ C' := abs_nonneg C
  set δ := min 1 (η / (4 * (C' * Su ^ 2 + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ η / (4 * (C' * Su ^ 2 + 1)) := min_le_right _ _
  have hsmall : C' * (Su * δ) ^ 2 ≤ η / 4 := by
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    have h1 : C' * (Su * δ) ^ 2 ≤ C' * Su ^ 2 * (η / (4 * (C' * Su ^ 2 + 1))) := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hδsq.trans hδ2) (by positivity)
    have h2 : C' * Su ^ 2 * (η / (4 * (C' * Su ^ 2 + 1))) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg Su, mul_nonneg hC' (sq_nonneg Su)]
    linarith
  have hεsum : ε * (2 * q * Q + Q) ≤ η / 4 := by
    have hpos : 0 < 4 * (2 * (q : ℝ) * Q + Q + 1) := by positivity
    have : ε * (4 * (2 * (q : ℝ) * Q + Q + 1)) = η := by simp only [ε]; field_simp
    nlinarith
  have he3 : ∀ᶠ n in atTop, ∀ a, ∀ ω : Fin d → ℝ, M.Δ n a * Me n a ω ≤ δ := by
    exact he3 δ hδ
  filter_upwards [hC, he3] with n hCn he3n
  have hb : ∀ ω : Fin d → ℝ, ∑ a, |u a| * (M.Δ n a * Me n a ω) ≤ Su * δ := by
    intro ω; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he3n a ω) (abs_nonneg _)
  obtain ⟨hup, hlo⟩ := hCn u (Su * δ) hb
  set W := p3SymSqS h S n (fun a => M.Δ n a * u a)
  set T := p3TrV Sig dSig n (fun a => M.Δ n a * u a)
  have hW0 : 0 ≤ W := integral_nonneg fun ω => sq_nonneg _
  have hWb : cD * W ≤ 2 * q * Q := cD_p3SymSq_le_of_norm hcD hm hnorm n u
  have hcW : 0 ≤ cD * W := mul_nonneg hcD.le hW0
  have hCb : C * (Su * δ) ^ 2 ≤ C' * (Su * δ) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hCb' : -(C' * (Su * δ) ^ 2) ≤ C * (Su * δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le C) (sq_nonneg (Su * δ)); linarith
  have hεW : ε * (cD * W) ≤ ε * (2 * q * Q) := mul_le_mul_of_nonneg_left hWb hε.le
  have e1 : (1 + ε) * cD * W = cD * W + ε * (cD * W) := by ring
  have e2 : (1 - ε) * cD * W = cD * W - ε * (cD * W) := by ring
  have e3 : ε * (2 * q * Q) + ε * Q = ε * (2 * q * Q + Q) := by ring
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> nlinarith [hεW, hcW]

end MLEJets.Bridge
