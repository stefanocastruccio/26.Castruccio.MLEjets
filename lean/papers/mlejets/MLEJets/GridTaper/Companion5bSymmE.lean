import MLEJets.GridTaper.Companion5bStep2E
import MLEJets.GridTaper.Companion5bSymmCol
/-!
# Companion Theorem 5(b): Step 2, the symmetrization term, for the extended regressors

* `LamSlow`: slow variation of `λ^h_N` on the lattice at the scale `(R_N/|k|)^{d/4}`, `R_N = cπ/h`;
* `lam_env_mass`: `∑_k |k|^{-d/2} R_N^{d/2} = O(D^e_{N,ββ})`;
* **`step2_symmE`**: `step2_symm` for `u^e_t` from `LamSlow` (the coordinates `j ≤ J` by `symm_a_tendsto` and
  `RegSlow` of the model, the coordinate `β` by `symm_col_tendsto`);
* **`thm5b'_of_lamSlow`**: `Thm5b'` from `LamSlow`, HB and HS.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology NNReal

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Slow variation of `λ^h_N`**: `(λ^h_N(k) - λ^h_N(ℓ))² ≤ ε² |k|^{-d/2} R_N^{d/2}` for `|ℓ - k| ≤ r`,
`|k| ≥ ρ(ε, r)`, eventually in `N`. -/
def LamSlow (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) : Prop :=
  ∀ ε > 0, ∀ r : ℝ, ∃ ρ : ℝ, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ρ ≤ ‖freqPt D.L k‖ → ‖freqPt D.L (l - k)‖ ≤ r →
      (aE D bβ N μ β k (Fin.last _) - aE D bβ N μ β l (Fin.last _)) ^ 2 ≤
        ε ^ 2 * (‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * (D.c * π / D.h N) ^ ((d : ℝ) / 2))

/-- The envelope mass: `∑_k |k|^{-d/2} R_N^{d/2} ≤ B D^e_{N,ββ}` eventually. -/
theorem lam_env_mass (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ B, ∀ᶠ N in atTop, ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * (D.c * π / D.h N) ^ ((d : ℝ) / 2) ≤
      B * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
  obtain ⟨κ, hκ, hDlow⟩ := diagE_last_lower R Mo A
  have hL : 0 < D.L := Mo.design.L_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hcp : 0 < D.c * π := mul_pos hc Real.pi_pos
  set Dn : ℕ → ℝ := fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) with hDn
  set Rf : ℕ → ℝ := fun N => D.c * π / D.h N with hRf
  have hRpos : ∀ N, 0 < Rf N := fun N => div_pos hcp (hh N)
  have hRt : Tendsto Rf atTop atTop := by
    have h0 : Tendsto D.h atTop (𝓝[>] 0) := Mo.h_nhdsGT
    have := tendsto_inv_nhdsGT_zero.comp h0
    simpa [Rf, div_eq_mul_inv] using this.const_mul_atTop hcp
  set D' : ℕ → ℝ := fun N => Dn N / Rf N ^ ((d : ℝ) / 2) with hD'
  have hrate : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d ((d : ℝ) / 4) (Rf N) ≤ D' N := by
    refine ⟨κ / (D.c * π) ^ (d : ℝ), by positivity, ?_⟩
    filter_upwards [hDlow] with N hN
    have hlt : 2 * ((d : ℝ) / 4) < d := by linarith
    simp only [envRate, hlt, ite_true, D']
    have hRN := hRpos N
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hRN _), mul_assoc, ← Real.rpow_add hRN]
    have e : (d : ℝ) - 2 * ((d : ℝ) / 4) + (d : ℝ) / 2 = (d : ℝ) := by ring
    rw [e]
    have e2 : Rf N ^ (d : ℝ) = (D.c * π) ^ (d : ℝ) * D.h N ^ (-(d : ℝ)) := by
      simp only [Rf]
      rw [Real.div_rpow hcp.le (hh N).le, Real.rpow_neg (hh N).le, div_eq_mul_inv]
    rw [e2, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hcp _).ne']
    exact hN
  obtain ⟨B, hB⟩ := env_mass_freqSet hdN hL Mo.design.K0_pos (γ := (d : ℝ) / 4) (by positivity)
    (by linarith) hRt hrate
  refine ⟨B, ?_⟩
  filter_upwards [hB] with N hN
  rw [show D.K N = GaussianLean.freqSet d D.L D.K₀ (Rf N) from Mo.K_eq N, ← Finset.sum_mul]
  have hRd : 0 < Rf N ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (hRpos N) _
  have := mul_le_mul_of_nonneg_right hN hRd.le
  simp only [D'] at this
  rw [mul_assoc, div_mul_cancel₀ _ hRd.ne'] at this
  exact this

/-- **The symmetrization term for the smoothness regressor.** -/
theorem symm_lam_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamSlow D bβ μ β) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((aE D bβ N μ β k (Fin.last _) - aE D bβ N μ β l (Fin.last _)) ^ 2 /
        gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _))) atTop (𝓝 0) := by
  obtain ⟨A', hA', hA's⟩ := lam_small_of R Mo A
  obtain ⟨κ, hκ, hDlow⟩ := diagE_last_lower R Mo A
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hDpos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _) := by
    filter_upwards [hDlow] with N hN
    exact lt_of_lt_of_le (mul_pos hκ (Real.rpow_pos_of_pos (hh N) _)) hN
  have hA2 : Tendsto (fun N => A' N ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)) atTop (𝓝 0) := by
    have := hA's.pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr' ?_
    filter_upwards [hDpos] with N hN
    rw [div_pow, Real.sq_sqrt hN.le]
  exact Mo.symm_col_tendsto (fun N k => aE D bβ N μ β k (Fin.last _))
    (fun N => gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)) (fun N => rfl)
    (fun N k => ‖freqPt D.L k‖ ^ (-(2 * ((d : ℝ) / 4))) * (D.c * π / D.h N) ^ ((d : ℝ) / 2))
    (fun N k => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (div_pos (mul_pos Mo.design.c_pos Real.pi_pos) (hh N)).le _))
    A' hA' hA2 hDpos (lam_env_mass R Mo A) H

/-- **Step 2, the symmetrization term, for `u^e_t`**, from the slow variation of `λ^h_N`. -/
theorem step2_symmE (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamSlow D bβ μ β) (t : Fin (J + 2) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (aE D bβ N μ β) t k - uW (D.K N) (aE D bβ N μ β) t l) ^ 2) atTop (𝓝 0) := by
  have hr := Mo.diagRate_of_pos (Mo.gridRegJ.toRestJ2 Mo).diag_rate_pos
  have hcol : ∀ j : Fin (J + 2), Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j)) atTop (𝓝 0) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact symm_lam_tendsto R Mo A H
    · refine (Mo.symm_a_tendsto hr Mo.gridRegJ.reg_slow i).congr fun N => ?_
      simp only [aE_castSucc, gramDiag_aE_castSucc]
      rfl
  have hrS0 : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, 0 ≤ rSq (D.S f N) (D.w N) k l :=
    fun N k _ l _ => rSq_nonneg (Mo.pgramInputs.posSemidef N) _ k l
  obtain ⟨C, hC0, hev⟩ := CompanionLoc.uW_sub_sq_le_sum (thm5b_posDef Mo A) (aE_diag_tendsto R Mo A)
    (normGramE_tendsto R Mo A) t
  have hlim : Tendsto (fun N => ∑ j, C * ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      ((aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j)) atTop
      (𝓝 (∑ _j : Fin (J + 2), C * 0)) :=
    tendsto_finsetSum _ fun j _ => (hcol j).const_mul C
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun k hk => Finset.sum_nonneg
    fun l hl => mul_nonneg (hrS0 N k hk l hl) (sq_nonneg _)) ?_ hlim
  filter_upwards [hev] with N hN
  calc _ ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
        (C * ∑ j, (aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hN k l) (hrS0 N k hk l hl)
    _ = ∑ k ∈ D.K N, ∑ l ∈ D.K N, ∑ j, C * (rSq (D.S f N) (D.w N) k l *
          ((aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k ∈ D.K N, ∑ j, ∑ l ∈ D.K N, C * (rSq (D.S f N) (D.w N) k l *
          ((aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j, ∑ k ∈ D.K N, ∑ l ∈ D.K N, C * (rSq (D.S f N) (D.w N) k l *
          ((aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j)) := Finset.sum_comm
    _ = ∑ j, C * ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
          ((aE D bβ N μ β k j - aE D bβ N μ β l j) ^ 2 / gramDiag (D.K N) (aE D bβ N μ β) j) := by
        simp only [Finset.mul_sum]

/-- **`Thm5b'` from the slow variation of `λ^h_N` (`LamSlow`), measurability of `β' ↦ B^h_j(k;β')` (HB), and the
random Gram/score limits of steps (b)–(d) (HS).** -/
theorem thm5b'_of_lamSlow
    (HL : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR → LamSlow D bβ μ β)
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HS : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
          (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) ∧
        IsLittleOP P atTop (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_symm (fun R Mo A => ⟨step2_symmE R Mo A (HL R Mo A)⟩) HB HS

end Microergodic.C5b
