import MLEJets.GridTaper.Companion5bHSGram2
/-!
# Companion Theorem 5(b), HS (Gram part), the deterministic perturbation by the mean value theorem

(supplement `app:unknownbeta`, Proposition `onestep`, step (d): "The replacement of `𝓗^c(θ̃)` by `𝓗^c(θ)` ... is
deterministic given `θ̃` and costs, in normalized operator norm, `O(|δβ| log N + …)`".)

* `sqErr_le_of_deriv` (general): `∑_k ∑_l (s_l(F_{kl}(b) - F_{kl}(β)))² ≤ (b - β)² ∑_k ∑_l (s_l M_{kl})²` when
  `|∂F_{kl}| ≤ M_{kl}` on `[β - ρ, β + ρ]`, `|b - β| ≤ ρ`;
* **`hsGramDet_unif_of_deriv`**: the hypothesis `hdet` of `hcT_tendsto_of_split`/`hcT_tendsto_of_pilot` from
  (i) `(Q(c₀)∇m_k(μ, β))_l = a^e_{k,l}` (`B^h_0(k;β) ≠ 0`), (ii) derivative bounds `M_{N,k,l}` for
  `β' ↦ (Q(c₀)∇m_k(μ, β'))_l` on `|β' - β| ≤ h^{d/4}log^{-3/2}`, and (iii)
  `(h^{d/4}log^{-3/2})² ∑_k ∑_l (D^e_{ll})^{-1} M_{N,k,l}² → 0`;
* **`hcT_tendsto_of_deriv`**: the Gram half of HS from (i)–(iii), the pilot rate, and the weighted pilot errors.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

section General

variable {ι : Type*} {p : ℕ}

/-- **Mean value bound for a normalized squared perturbation.** -/
lemma sqErr_le_of_deriv (K : Finset ι) (s : Fin p → ℝ) (F F' : ι → Fin p → ℝ → ℝ) (M : ι → Fin p → ℝ)
    (β ρ b : ℝ)
    (hd : ∀ k ∈ K, ∀ l, ∀ x ∈ Icc (β - ρ) (β + ρ), HasDerivAt (F k l) (F' k l x) x ∧ |F' k l x| ≤ M k l)
    (hb : |b - β| ≤ ρ) :
    ∑ k ∈ K, ∑ l, (s l * (F k l b - F k l β)) ^ 2 ≤ (b - β) ^ 2 * ∑ k ∈ K, ∑ l, (s l * M k l) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hb
  have hβmem : β ∈ Icc (β - ρ) (β + ρ) := ⟨by linarith, by linarith⟩
  have hbmem : b ∈ Icc (β - ρ) (β + ρ) := by
    rcases abs_le.1 hb with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hmvt := (convex_Icc (β - ρ) (β + ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F k l) (f' := F' k l) (C := M k l)
    (fun x hx => ((hd k hk l x hx).1).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact (hd k hk l x hx).2) hβmem hbmem
  simp only [Real.norm_eq_abs] at hmvt
  have hM : 0 ≤ M k l := (abs_nonneg _).trans (hd k hk l β hβmem).2
  have h2 : (F k l b - F k l β) ^ 2 ≤ (M k l * |b - β|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmvt 2
  calc (s l * (F k l b - F k l β)) ^ 2 = s l ^ 2 * (F k l b - F k l β) ^ 2 := by ring
    _ ≤ s l ^ 2 * (M k l * |b - β|) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (b - β) ^ 2 * (s l * M k l) ^ 2 := by rw [mul_pow, sq_abs]; ring

end General

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **The deterministic half of the Gram perturbation by the mean value theorem.** -/
theorem hsGramDet_unif_of_deriv (F' : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ → ℝ)
    (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hFa : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l,
      (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β k) l = aE D bβ N μ β k l)
    (hd : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      HasDerivAt (fun β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) (F' N k l x) x ∧
        |F' N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ b, |b - β| ≤ δ * |pilotRateH D N| →
      |hsGramDet D bβ μ β N b| < ε := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hFa, hd, (tendsto_order.1 hM).2 ε hε] with N hFaN hdN hMN b hb
  rw [one_mul] at hb
  have h0 : 0 ≤ hsGramDet D bβ μ β N b :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg h0]
  have e : hsGramDet D bβ μ β N b = ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
        ((fun k l β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) k l b -
          (fun k l β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) k l β)) ^ 2 := by
    unfold hsGramDet
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l _ => ?_
    simp only
    rw [hFaN k hk l]
  rw [e]
  refine (sqErr_le_of_deriv (D.K N) _ (fun k l β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) (F' N)
    (M N) β |pilotRateH D N| b hdN hb).trans_lt (lt_of_le_of_lt ?_ hMN)
  have hS : 0 ≤ ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hS
  rw [← sq_abs (pilotRateH D N), ← sq_abs (b - β)]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- **HS, Gram half** (`Ĥ^c_N →P G_{e,c}`) from: the pilot rate; the deterministic mean-value inputs (i)–(iii) of
`hsGramDet_unif_of_deriv`; and the weighted pilot errors of `hsGramRand_tendsto`. -/
theorem hcT_tendsto_of_deriv (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (F' : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ → ℝ) (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hFa : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l,
      (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β k) l = aE D bβ N μ β k l)
    (hd : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      HasDerivAt (fun β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) (F' N k l x) x ∧
        |F' N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0))
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0)
    (hc : TendstoInProb P atTop (fun N ω =>
      (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (Bh D bβ N (βt N (ξ N ω).ofLp) 0 k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) :=
  hcT_tendsto_of_pilot R Mo A ξ βt hβ (hsGramDet_unif_of_deriv F' M hFa hd hM) hμ hc

/-- Input (i) of `hsGramDet_unif_of_deriv` holds under the model (`B^h_0 > 0`): at the truth,
`Q(c₀)∇m_k(μ, β) = a^e_k`. -/
lemma Qc_gradm_true_eq (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (N : ℕ) (k : Fin d → ℤ)
    (l : Fin (J + 2)) : (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β k) l = aE D bβ N μ β k l := by
  have hB : Bh D bβ N β 0 k ≠ 0 := (Mo.positivity.B0_pos N k).ne'
  rw [Qc_mulVec_apply]
  induction l using Fin.lastCases with
  | last =>
    have h0 : (0 : Fin (J + 2)) = Fin.castSucc 0 := rfl
    simp only [gradm, aE, snoc, h0, Fin.snoc_castSucc, Fin.snoc_last, div_self hB, lamh, cTrue, ite_true]
    ring
  | cast i =>
    have hne : (Fin.castSucc i : Fin (J + 2)) ≠ Fin.last (J + 1) := Fin.castSucc_ne_last i
    simp only [hne, ite_false, add_zero, gradm, aE, snoc, Fin.snoc_castSucc]
    rfl

/-- **HS, Gram half**, with input (i) discharged: from the pilot rate, the derivative bounds (ii)–(iii) of
`hsGramDet_unif_of_deriv`, and the weighted pilot errors of `hsGramRand_tendsto`. -/
theorem hcT_tendsto_of_deriv' (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (F' : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ → ℝ) (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hd : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      HasDerivAt (fun β' => (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ β' k) l) (F' N k l x) x ∧
        |F' N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0))
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0)
    (hc : TendstoInProb P atTop (fun N ω =>
      (cT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp - cTrue D μ N) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (Bh D bβ N (βt N (ξ N ω).ofLp) 0 k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) :=
  hcT_tendsto_of_deriv R Mo A ξ βt hβ F' M
    (Eventually.of_forall fun N k _ l => Qc_gradm_true_eq Mo N k l) hd hM hμ hc

end Microergodic.C5b
