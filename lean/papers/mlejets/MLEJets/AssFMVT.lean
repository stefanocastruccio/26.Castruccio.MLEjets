import MLEJets.GammaSAssEFG

/-!
# `sec:unknown`: the density near the truth from Assumption F(i) and the log-scale structure

For a log-density `L` on `Jet p = ℝ × ℝ^p × ℝ` that is `C²` in `ϑ` on an open set `U` (`AssF.smooth`):
* `pd_eq_comb`: the directional derivative is linear in the direction,
  `∂_vL = v_τ∂_τL + Σ_j v_{θ_j}∂_{θ_j}L + v_β∂_βL`;
* `pd_tau_of_logScale`: with the paper's log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)`, `∂_τL = 1`;
* `logL_mvt`: on a convex `U ∋ ϑ₀`, by the mean value theorem along the segment and Assumption F(i)
  (`|∂_{θ_j}L| ≤ Cw_j ≤ C`, `|∂_βL + log(1+|ω|²)| ≤ C`),
  `|L(ϑ,ω) - L(ϑ₀,ω) + (β-β₀)log(1+|ω|²)| ≤ |τ-τ₀| + CΣ_j|θ_j-θ_{0j}| + C|β-β₀|`,
  i.e. `f_ϑ = f_{ϑ₀}(1+|ω|²)^{-(β-β₀)}e^{O(|ϑ-ϑ₀|)}`: the bound `f_ϑ ≤ C(1+|ω|)^{-2β₀+2|β-β₀|}` near `ϑ₀`.
-/

namespace MLEJets.Partials19b

open Real

variable {p d : ℕ}

/-- Every direction is the combination of the coordinate directions. -/
lemma jet_decomp (v : Jet p) : v = v.1 • eTau + ∑ j, v.2.1 j • eTh j + v.2.2 • eBe := by
  obtain ⟨a, b, c⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [eTau, eTh, eBe, Prod.fst_sum]
  · ext i; simp [eTau, eTh, eBe, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [eTau, eTh, eBe, Prod.snd_sum]

/-- At a point of differentiability, `∂_vL = DL(v)`. -/
lemma pd_eq_fderiv {L : Jet p → (Fin d → ℝ) → ℝ} {x : Jet p} {ω : Fin d → ℝ}
    (hd : DifferentiableAt ℝ (fun y => L y ω) x) (v : Jet p) :
    pd L x v ω = fderiv ℝ (fun y => L y ω) x v := by
  unfold pd
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact this.deriv

/-- **Linearity of the partial derivative in the direction.** -/
lemma pd_eq_comb {L : Jet p → (Fin d → ℝ) → ℝ} {x : Jet p} {ω : Fin d → ℝ}
    (hd : DifferentiableAt ℝ (fun y => L y ω) x) (v : Jet p) :
    pd L x v ω = v.1 * pd L x eTau ω + ∑ j, v.2.1 j * pd L x (eTh j) ω + v.2.2 * pd L x eBe ω := by
  simp only [pd_eq_fderiv hd]
  conv_lhs => rw [jet_decomp v]
  simp [map_add, map_sum, map_smul, smul_eq_mul]

/-- With the log-scale structure `L(τ,θ,β) = τ + L(0,θ,β)`, `∂_τL = 1`. -/
lemma pd_tau_of_logScale {L : Jet p → (Fin d → ℝ) → ℝ} (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (x : Jet p) (ω : Fin d → ℝ) : pd L x eTau ω = 1 := by
  unfold pd
  have : (fun t : ℝ => L (x + t • eTau) ω) = fun t => (x.1 + t) + L (0, x.2) ω := by
    funext t; rw [hLS]; simp [eTau]; rw [Prod.mk_zero_zero, add_zero]
  rw [this]
  have h := ((hasDerivAt_id (0 : ℝ)).const_add x.1).add_const (L (0, x.2) ω)
  simp [h.deriv]

lemma wEnv_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) : wEnv γ ω ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith [eNorm_nonneg ω]) (by linarith)

/-- **The mean value bound** for `L` near `ϑ₀` on a convex open `U`, from Assumption F(i) and the log-scale structure. -/
theorem logL_mvt {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ ω,
      |L x ω - L x₀ ω + (x.2.2 - x₀.2.2) * Real.log (1 + nsq ω)| ≤
        |x.1 - x₀.1| + C * ∑ j, |x.2.1 j - x₀.2.1 j| + C * |x.2.2 - x₀.2.2| := by
  obtain ⟨C, hC⟩ := hF.first
  have hC0 : 0 ≤ C := by
    have := (hC x₀ hx₀ 0).2; exact (abs_nonneg _).trans this
  refine ⟨C, hC0, fun x hx ω => ?_⟩
  set v := x - x₀
  set ℓ := Real.log (1 + nsq ω)
  set g : ℝ → ℝ := fun t => L (x₀ + t • v) ω + (x₀.2.2 + t * v.2.2) * ℓ
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • v ∈ U := by
    intro t ht
    have := hUc.add_smul_sub_mem hx₀ hx ht
    simpa [v] using this
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun y => L y ω) (x₀ + t • v) := fun t ht =>
    ((hF.smooth ω).contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt (by norm_num)
  set g' : ℝ → ℝ := fun t => pd L (x₀ + t • v) v ω + v.2.2 * ℓ
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    have hd := hdiff t ht
    have hl : HasDerivAt (fun s : ℝ => x₀ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    have h1 := hd.hasFDerivAt.comp_hasDerivAt t hl
    have h2 : HasDerivAt (fun s : ℝ => (x₀.2.2 + s * v.2.2) * ℓ) (v.2.2 * ℓ) t := by
      simpa using (((hasDerivAt_id t).mul_const v.2.2).const_add x₀.2.2).mul_const ℓ
    refine (HasDerivAt.add h1 h2).hasDerivWithinAt.congr_deriv ?_
    simp only [g', pd_eq_fderiv hd]
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤
      |v.1| + C * ∑ j, |v.2.1 j| + C * |v.2.2| := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    set y := x₀ + t • v
    have hy := hseg t ht'
    obtain ⟨hθ, hβ⟩ := hC y hy ω
    rw [Real.norm_eq_abs]
    simp only [g', pd_eq_comb (hdiff t ht') v, pd_tau_of_logScale hLS, mul_one]
    have e : v.1 + ∑ j, v.2.1 j * pd L y (eTh j) ω + v.2.2 * pd L y eBe ω + v.2.2 * ℓ =
        v.1 + ∑ j, v.2.1 j * pd L y (eTh j) ω + v.2.2 * (pd L y eBe ω + ℓ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, mul_comm C]
      refine mul_le_mul_of_nonneg_left ((hθ j).trans ?_) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (wEnv_le_one (hF.order j).1 ω) hC0).trans (by rw [mul_one])
    · rw [abs_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (a := 0) (b := 1)
    (fun t ht => hg t ht) hb 1 (Set.right_mem_Icc.2 zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, mul_one] at key
  have e1 : g 1 - g 0 = L x ω - L x₀ ω + (x.2.2 - x₀.2.2) * ℓ := by
    simp only [g, v, one_smul, zero_smul, add_zero, one_mul, zero_mul, add_sub_cancel]
    simp only [Prod.snd_sub]; ring
  rw [e1] at key
  simpa [v, Prod.fst_sub, Prod.snd_sub] using key

end MLEJets.Partials19b
