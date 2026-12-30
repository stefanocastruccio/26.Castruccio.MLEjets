import MLEJets.Bridge.QuCommuteNl_56d

/-!
# `prop:qucommute` without measurement error: the decoupling and the efficient information

Paper: `supp/part1.tex`, proof of `prop:qucommute` (noiseless branch).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Matrix GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Part1Lower
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The off-diagonal step on sequences: a correlation tends to `0` when the boundary diagonal entry is sharp. -/
lemma offdiag_56d {IJ Ib x X UJ Ub w lg : ℕ → ℝ} {κ cw C1 C2 : ℝ} (hκ : 0 < κ) (hcw : 0 < cw) (hC2 : 0 ≤ C2)
    (hlg : Tendsto lg atTop atTop) (hJJ : Tendsto (fun n => IJ n / lg n) atTop (𝓝 κ))
    (hw : ∀ᶠ n in atTop, 0 < w n) (h3 : ∀ᶠ n in atTop, cw * w n ≤ Ib n)
    (hq : ∀ᶠ n in atTop, (x n - X n / 2) ^ 2 ≤ (UJ n - IJ n) * (Ub n / 2 - Ib n))
    (hU0 : ∀ᶠ n in atTop, IJ n ≤ UJ n) (hUb0 : ∀ᶠ n in atTop, 0 ≤ Ub n)
    (hup : ∀ ε > 0, ∀ᶠ n in atTop, UJ n ≤ (κ + ε) * lg n)
    (hcr : ∀ᶠ n in atTop, |X n| ≤ C1 * Real.sqrt (w n)) (hsq : ∀ᶠ n in atTop, Ub n ≤ C2 * w n) :
    Tendsto (fun n => x n / Real.sqrt (IJ n * Ib n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ρ : ℝ := (ε / 2) ^ 2 * (κ / 2 * cw)
  have hρ : 0 < ρ := by positivity
  set ε' : ℝ := ρ / (8 * (C2 + 1))
  have hε' : 0 < ε' := by positivity
  filter_upwards [hJJ.eventually (lt_mem_nhds (by linarith : κ - ε' < κ)),
    hJJ.eventually (lt_mem_nhds (by linarith : κ / 2 < κ)), hw, h3, hq, hU0, hUb0, hup ε' hε', hcr, hsq,
    hlg.eventually_ge_atTop (C1 ^ 2 / ρ + 1)] with n a1 a2 hw h3 hq hU0 hUb0 hup hcr hsq h6
  have hpos : 0 ≤ C1 ^ 2 / ρ := by positivity
  have hlog0 : 0 < lg n := by linarith
  rw [lt_div_iff₀ hlog0] at a1 a2
  have hIb : 0 < Ib n := lt_of_lt_of_le (by positivity) h3
  have hDb : (UJ n - IJ n) * (Ub n / 2 - Ib n) ≤ 2 * ε' * lg n * (C2 * w n) := by
    have b1 : UJ n - IJ n ≤ 2 * ε' * lg n := by linarith
    have b2 : Ub n / 2 - Ib n ≤ C2 * w n := by linarith
    exact (mul_le_mul_of_nonneg_left b2 (sub_nonneg.2 hU0)).trans (mul_le_mul_of_nonneg_right b1 (by positivity))
  have hX2 : X n ^ 2 ≤ C1 ^ 2 * w n := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hcr 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hw.le]
  have t1 : x n ^ 2 ≤ 2 * (x n - X n / 2) ^ 2 + 2 * (X n / 2) ^ 2 := by nlinarith [sq_nonneg (x n - X n)]
  have t2 : 4 * ε' * C2 ≤ ρ / 2 := by
    have : 4 * ε' * (C2 + 1) = ρ / 2 := by simp only [ε']; field_simp; norm_num
    linarith
  have t3 : C1 ^ 2 ≤ ρ * lg n := by
    have : C1 ^ 2 / ρ ≤ lg n := by linarith
    rwa [div_le_iff₀ hρ, mul_comm] at this
  have t4 : x n ^ 2 ≤ (4 * ε' * C2 * lg n + C1 ^ 2 / 2) * w n := by
    have := hq.trans hDb
    linarith
  have t5 : 4 * ε' * C2 * lg n + C1 ^ 2 / 2 ≤ ρ * lg n := by
    have := mul_le_mul_of_nonneg_right t2 hlog0.le
    linarith
  have hx2 : x n ^ 2 ≤ (ε / 2) ^ 2 * (IJ n * Ib n) := by
    refine (t4.trans (mul_le_mul_of_nonneg_right t5 hw.le)).trans ?_
    have h7 : (κ / 2 * lg n) * (cw * w n) ≤ IJ n * Ib n := mul_le_mul a2.le h3 (by positivity)
      (le_trans (by positivity) a2.le)
    calc ρ * lg n * w n = (ε / 2) ^ 2 * ((κ / 2 * lg n) * (cw * w n)) := by simp only [ρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have hp : 0 < IJ n * Ib n := mul_pos (lt_trans (by positivity) a2) hIb
  have hs := Real.sqrt_pos.2 hp
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  have h8 : |x n| ≤ ε / 2 * Real.sqrt (IJ n * Ib n) := by
    refine abs_le_of_sq_le_sq (hx2.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, Real.sq_sqrt hp.le]
  have := mul_pos hε hs
  linarith

/-- The efficient information of a well-conditioned family of matrices whose correlations with coordinate `J` vanish. -/
lemma effInfo_lim_56d {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {m : ℕ → Fin q → ℝ} {J : Fin q} {lg : ℕ → ℝ} {κ cl Cup : ℝ}
    (hcl : 0 < cl) (hCup : 0 < Cup) (hlg : Tendsto lg atTop atTop) (hm : ∀ᶠ n in atTop, ∀ b, 0 < m n b)
    (hlow : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, cl * ∑ a, v a ^ 2 * m n a ≤ v ⬝ᵥ (I n *ᵥ v))
    (hupp : ∀ᶠ n in atTop, ∀ a, I n a a ≤ Cup * m n a) (hsym : ∀ n a b, I n a b = I n b a)
    (hoff : ∀ b, b ≠ J → Tendsto (fun n => I n J b / Real.sqrt (I n J J * I n b b)) atTop (𝓝 0))
    (hJJ : Tendsto (fun n => I n J J / lg n) atTop (𝓝 κ)) :
    Tendsto (fun n => P2effInfo (I n) J / lg n) atTop (𝓝 κ) := by
  classical
  have hIpos : ∀ᶠ n in atTop, ∀ b, 0 < I n b b := by
    filter_upwards [hlow, hm] with n hn h2 b
    have h1 := hn (Pi.single b 1)
    have e1 : ∑ a, (Pi.single b (1 : ℝ) : Fin q → ℝ) a ^ 2 * m n a = m n b := by
      rw [Finset.sum_eq_single b (fun a _ ha => by rw [Pi.single_eq_of_ne ha]; ring) (by simp)]; simp
    have e2 : (Pi.single b (1 : ℝ) : Fin q → ℝ) ⬝ᵥ (I n *ᵥ Pi.single b 1) = I n b b := by
      simp [mulVec_single_one, single_one_dotProduct]
    rw [e1, e2] at h1; exact lt_of_lt_of_le (mul_pos hcl (h2 b)) h1
  set δ : ℕ → Fin q → ℝ := fun n b => if 0 < I n b b then (Real.sqrt (I n b b))⁻¹ else 1 with hδdef
  have hδ : ∀ n b, 0 < δ n b := fun n b => by
    simp only [δ]; split_ifs with h1
    · exact inv_pos.2 (Real.sqrt_pos.2 h1)
    · exact one_pos
  have hδ2 : ∀ n b, 0 < I n b b → δ n b ^ 2 * I n b b = 1 := fun n b h1 => by
    simp only [δ, if_pos h1]; rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  have hoff' : ∀ b, b ≠ J → Tendsto (fun n => P2norm (δ n) (I n) J b) atTop (𝓝 0) := fun b hb => by
    refine (hoff b hb).congr' ?_
    filter_upwards [hIpos] with n h1
    rw [P2norm_apply]
    simp only [δ, if_pos (h1 J), if_pos (h1 b)]
    rw [Real.sqrt_mul (h1 J).le]
    have := (Real.sqrt_pos.2 (h1 J)).ne'; have := (Real.sqrt_pos.2 (h1 b)).ne'
    field_simp
  have hdiag : Tendsto (fun n => P2norm (δ n) (I n) J J) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hIpos] with n h1
    rw [P2norm_apply, ← hδ2 n J (h1 J)]; ring
  have hG : ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, cl / Cup * ∑ a, v a ^ 2 ≤ v ⬝ᵥ (P2norm (δ n) (I n) *ᵥ v) := by
    filter_upwards [hlow, hIpos, hupp] with n h1 h2 h4 v
    rw [P2norm_dot]
    refine le_trans ?_ (h1 _)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h5 := hδ2 n a (h2 a)
    have h6 : 1 ≤ δ n a ^ 2 * (Cup * m n a) := by
      rw [← h5]; exact mul_le_mul_of_nonneg_left (h4 a) (sq_nonneg _)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ cl / Cup * v a ^ 2)
    calc cl / Cup * v a ^ 2 = cl / Cup * v a ^ 2 * 1 := by ring
      _ ≤ _ := h7
      _ = _ := by field_simp
  refine effInfo_tendsto_55g (δ := δ) hδ (c := cl / Cup) (by positivity) hG hdiag (fun b hb => ⟨hoff' b hb, ?_⟩)
    (hlg.eventually_gt_atTop 0) ?_
  · refine (hoff' b hb).congr fun n => ?_
    rw [P2norm_apply, P2norm_apply, hsym n b]; ring
  · refine hJJ.congr' ?_
    filter_upwards [hIpos] with n h1
    have h3 := hδ2 n J (h1 J)
    have h4 : (δ n J ^ 2)⁻¹ = I n J J := by
      have := (hδ n J).ne'
      field_simp; linarith
    rw [h4]

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ : Fin q → ℝ}
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (xd n))

/-- The quadratic form of the information in centred coordinates is that in raw coordinates at `w + 2Lw_βe_τ`. -/
lemma quad_shift_56d (n : ℕ) (w : Fin q → ℝ) :
    w ⬝ᵥ (P.Iβ L K xd hx n *ᵥ w) =
      (w + Pi.single P.iτ (2 * L n * w P.iβ)) ⬝ᵥ
        (P.Iβ (fun _ => 0) K xd hx n *ᵥ (w + Pi.single P.iτ (2 * L n * w P.iβ))) := by
  have key : ∀ (L' : ℕ → ℝ) (v : Fin q → ℝ), v ⬝ᵥ (P.Iβ L' K xd hx n *ᵥ v) =
      trN_56d (xd n) P.f0 (fun ω => (v P.iτ + 2 * v P.iβ * L' n) +
        ∑ b ∈ Finset.univ.erase P.iτ, v b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1))
        (fun ω => (v P.iτ + 2 * v P.iβ * L' n) +
        ∑ b ∈ Finset.univ.erase P.iτ, v b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)) := fun L' v => by
    have h := Bridge.P1CovData.quad_info_eq_trace (C := P.p1CovC L' K xd (fun _ _ => 1)) hx (P.p1CovC_pos L' K xd _)
      (DrE := P.DrC L' (fun _ _ => 1)) (P.DrC_int L' _) n v
    refine h.trans ?_
    simp only [p1CovC_η0, p1CovC_f0, P.sv_DrC_one]
    rfl
  rw [key, key]
  have e : ∀ ω : E, (w P.iτ + 2 * w P.iβ * L n) +
        ∑ b ∈ Finset.univ.erase P.iτ, w b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) =
      ((w + Pi.single P.iτ (2 * L n * w P.iβ) : Fin q → ℝ) P.iτ + 2 * (w + Pi.single P.iτ (2 * L n * w P.iβ) :
        Fin q → ℝ) P.iβ * 0) + ∑ b ∈ Finset.univ.erase P.iτ,
          (w + Pi.single P.iτ (2 * L n * w P.iβ) : Fin q → ℝ) b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) := fun ω => by
    have h1 : ∑ b ∈ Finset.univ.erase P.iτ, (w + Pi.single P.iτ (2 * L n * w P.iβ) : Fin q → ℝ) b *
        P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) =
        ∑ b ∈ Finset.univ.erase P.iτ, w b * P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) :=
      Finset.sum_congr rfl fun b hb => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb), add_zero]
    rw [h1, Pi.add_apply, Pi.single_eq_same]; ring
  simp only [← e]

/-- The shear `w ↦ w + tw_βe_τ` on `{w_J = 1}`. -/
def shearN_56d (J : Fin q) (hJτ : J ≠ P.iτ) (t : ℝ) :
    {w : Fin q → ℝ // w J = 1} ≃ {w : Fin q → ℝ // w J = 1} where
  toFun w := ⟨w.1 + Pi.single P.iτ (t * w.1 P.iβ), by simp [w.2, Pi.single_apply, hJτ]⟩
  invFun w := ⟨w.1 + Pi.single P.iτ (-t * w.1 P.iβ), by simp [w.2, Pi.single_apply, hJτ]⟩
  left_inv w := by
    apply Subtype.ext; funext a
    by_cases h : a = P.iτ
    · subst h; simp [Pi.single_apply, P.τβ.symm]
    · simp [Pi.single_apply, h, P.τβ.symm]
  right_inv w := by
    apply Subtype.ext; funext a
    by_cases h : a = P.iτ
    · subst h; simp [Pi.single_apply, P.τβ.symm]
    · simp [Pi.single_apply, h, P.τβ.symm]

/-- The efficient information about `θ_J` is the same in centred and in raw coordinates. -/
theorem effInfoN_raw_eq_56d {J : Fin q} (hJτ : J ≠ P.iτ) (n : ℕ) :
    P2effInfo (P.Iβ L K xd hx n) J = P2effInfo (P.Iβ (fun _ => 0) K xd hx n) J := by
  unfold P2effInfo
  exact (P.shearN_56d J hJτ (2 * L n)).iInf_congr fun w => (P.quad_shift_56d L K xd hx n w.1).symm

end NlBetaFamily

end MLEJets.NlBeta
end
