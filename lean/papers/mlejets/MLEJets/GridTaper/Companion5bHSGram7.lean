import MLEJets.GridTaper.Companion5bHSGram6
/-!
# Companion Theorem 5(b), HS (Gram part), the deterministic centring `c₀ = 2μ_0 log N`

* `hsGramDet_of_bound`: the deterministic hypothesis `hdet` from the size bound on `gradmDeriv` (G1);
* `hsGramRand0_eq`, `hsGramRand0_le`: the random part with centring `c₀` is the `μ̃`-part only;
* **`hcT0_tendsto_of_bound`**: `D^{e -1/2} 𝓗^{c₀}(θ̃) D^{e -1/2} →P G_{e,c}` from the pilot rate, G1 and G2 only.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **`hdet` from the size bound G1** (differentiability discharged). -/
theorem hsGramDet_of_bound (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hMb : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      |gradmDeriv D bβ μ N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ b, |b - β| ≤ δ * |pilotRateH D N| →
      |hsGramDet D bβ μ β N b| < ε := by
  have hγ : ∀ j, 0 ≤ γ j := fun j => by
    have := Mo.gamma_mono.monotone (Fin.zero_le j); rw [Mo.gamma_zero] at this; exact this
  obtain ⟨hlo, hhi⟩ := A.mem
  have h2β := Mo.two_beta
  set ρ := min (min (β - lo) (hi - β)) ((2 * β - d) / 2) / 2
  have hρ : 0 < ρ := by
    have := lt_min (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)) (show 0 < (2 * β - d) / 2 by linarith)
    positivity
  have hρ1 : 2 * ρ ≤ β - lo := by
    have := min_le_left (min (β - lo) (hi - β)) ((2 * β - d) / 2)
    have := min_le_left (β - lo) (hi - β); simp only [ρ]; linarith
  have hρ2 : 2 * ρ ≤ hi - β := by
    have := min_le_left (min (β - lo) (hi - β)) ((2 * β - d) / 2)
    have := min_le_right (β - lo) (hi - β); simp only [ρ]; linarith
  have hρ3 : 2 * ρ ≤ (2 * β - d) / 2 := by
    have := min_le_right (min (β - lo) (hi - β)) ((2 * β - d) / 2); simp only [ρ]; linarith
  have hsmall : ∀ᶠ N in atTop, |pilotRateH D N| < ρ := by
    have := (pilotRateH_tendsto Mo).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  refine hsGramDet_unif_of_deriv (gradmDeriv D bβ μ) M
    (Eventually.of_forall fun N k _ l => Qc_gradm_true_eq Mo N k l) ?_ hM
  filter_upwards [hMb, hsmall] with N hN hrN k hk l x hx
  refine ⟨?_, hN k hk l x hx⟩
  have hxlo : β - ρ ≤ x := by linarith [hx.1]
  have hxhi : x ≤ β + ρ := by linarith [hx.2]
  have hxI : x ∈ Set.Ioo lo hi := ⟨by linarith, by linarith⟩
  have hxd : (d : ℝ) < 2 * x := by linarith
  have hB0 : Bh D bβ N x 0 k ≠ 0 := (Bh0_pos_of_mem Mo A hγ hxI hxd N k).ne'
  induction l using Fin.lastCases with
  | last =>
    simp only [gradmDeriv, Fin.lastCases_last]
    exact hasDerivAt_Qc_gradm_last A hγ hxI hxd _ N k hB0
  | cast i =>
    simp only [gradmDeriv, Fin.lastCases_castSucc]
    exact hasDerivAt_Qc_gradm_cast A hγ hxI hxd _ N k hB0 i

section Defs

variable (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)

/-- The normalized re-centred random Gram matrix with the deterministic centring `c₀ = 2μ_0 log N`. -/
def HcT0 (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  invSqrtD (D.K N) (aE D bβ N μ β) * gramOn (D.K N) (fun m => Qc (cTrue D μ N) *ᵥ gT D bβ N βt y m) *
    invSqrtD (D.K N) (aE D bβ N μ β)

/-- The random (`μ̃`) part of the regressor perturbation, centring `c₀`. -/
def hsGramRand0 (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) : ℝ :=
  ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
    ((Qc (cTrue D μ N) *ᵥ gT D bβ N βt y k) l - (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ βt k) l)) ^ 2

lemma hsGramRand0_eq (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    hsGramRand0 D bβ μ β N βt y =
      ∑ k ∈ D.K N, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ *
        ∑ j, (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2 := by
  unfold hsGramRand0
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Fin.last (J + 1))]
  · congr 2
    rw [Qc_mulVec_apply, Qc_mulVec_apply, ite_eq_left rfl, ite_eq_left rfl]
    have h0 : (0 : Fin (J + 2)) = Fin.castSucc 0 := rfl
    simp only [gT, gradm, snoc, h0, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [sub_mul, sub_div, Finset.sum_sub_distrib]
    ring
  · intro l _ hl
    obtain ⟨i, rfl⟩ : ∃ i : Fin (J + 1), i.castSucc = l := Fin.exists_castSucc_eq.2 hl
    rw [Qc_mulVec_apply, Qc_mulVec_apply, ite_eq_right hl, ite_eq_right hl]
    simp [gT, gradm, snoc, Fin.snoc_castSucc]
  · simp

lemma hsGramRand0_le (N : ℕ) (βt : ℝ) (y : Fin (D.n N) → ℝ) :
    hsGramRand0 D bβ μ β N βt y ≤
      (J + 1) * ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 *
          ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
            ∑ k ∈ D.K N, (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2) := by
  rw [hsGramRand0_eq]
  set s := (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹
  have hk : ∀ k ∈ D.K N, (s * ∑ j, (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2 ≤
      (J + 1) * ∑ j, (muTilde D bβ N βt y j - μ j) ^ 2 * (s ^ 2 * (dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2) := by
    intro k _
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j => (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at this
    rw [mul_pow]
    calc s ^ 2 * (∑ j, (muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k / Bh D bβ N βt 0 k) ^ 2
        ≤ s ^ 2 * ((J + 1) * ∑ j, ((muTilde D bβ N βt y j - μ j) * dBh D bβ N βt j k /
            Bh D bβ N βt 0 k) ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  refine (Finset.sum_le_sum hk).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

end Defs

/-- **The Gram half of HS with the deterministic centring `c₀`**: from the pilot rate, the size bound G1 on
`gradmDeriv`, and the weighted `μ̃` errors G2 (no input on `ĉ`). -/
theorem hcT0_tendsto_of_bound (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D))
    (M : ℕ → (Fin d → ℤ) → Fin (J + 2) → ℝ)
    (hMb : ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l, ∀ x ∈ Icc (β - |pilotRateH D N|) (β + |pilotRateH D N|),
      |gradmDeriv D bβ μ N k l x| ≤ M N k l)
    (hM : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * M N k l) ^ 2) atTop (𝓝 0))
    (hμ : ∀ j, TendstoInProb P atTop (fun N ω =>
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0) :
    TendstoInProb P atTop (fun N ω => toPi (HcT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
      (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  refine gram_tendstoInProb_of_perturb (fun N => D.K N) (fun N => aE D bβ N μ β)
    (fun N ω k => Qc (cTrue D μ N) *ᵥ gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp k)
    _ (normGramE_tendsto R Mo A) ?_
  have hD := tendstoInProb_comp_of_unif (P := P) β (pilotRateH D) (hsGramDet D bβ μ β)
    (fun N ω => βt N (ξ N ω).ofLp) hβ (hsGramDet_of_bound Mo A M hMb hM)
  have hsum : TendstoInProb P atTop (fun N ω => ∑ j,
      (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0 := by
    have : ∀ t : Finset (Fin (J + 1)), TendstoInProb P atTop (fun N ω => ∑ j ∈ t,
        (muTilde D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp j - μ j) ^ 2 *
        ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) (Fin.last (J + 1))))⁻¹ ^ 2 *
          ∑ k ∈ D.K N, (dBh D bβ N (βt N (ξ N ω).ofLp) j k / Bh D bβ N (βt N (ξ N ω).ofLp) 0 k) ^ 2)) 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using tendstoInProb_const (P := P) (l := atTop) (0 : ℝ)
      | insert j t hj ih =>
        simp only [Finset.sum_insert hj]
        simpa using (hμ j).add ih
    exact this Finset.univ
  have hS := ((tendstoInProb_const (P := P) (l := atTop) (2 : ℝ)).smul hD).add
    ((tendstoInProb_const (P := P) (l := atTop) (2 * ((J : ℝ) + 1))).smul hsum)
  simp only [smul_eq_mul, mul_zero, add_zero] at hS
  refine tendstoInProb_zero_of_le hS fun N ω => ?_
  have h0 : 0 ≤ ∑ k ∈ D.K N, ∑ l, ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
      ((Qc (cTrue D μ N) *ᵥ gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp k) l - aE D bβ N μ β k l)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ hsGramDet D bβ μ β N (βt N (ξ N ω).ofLp) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsp := sqErr_split (D.K N) (fun l => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹)
    (fun k => Qc (cTrue D μ N) *ᵥ gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp k)
    (fun k => Qc (cTrue D μ N) *ᵥ gradm D bβ N μ (βt N (ξ N ω).ofLp) k) (aE D bβ N μ β)
  have hR := hsGramRand0_le D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp
  have hR' : hsGramRand0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp = ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
        ((Qc (cTrue D μ N) *ᵥ gT D bβ N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp k) l -
          (Qc (cTrue D μ N) *ᵥ gradm D bβ N μ (βt N (ξ N ω).ofLp) k) l)) ^ 2 := rfl
  have hDet : hsGramDet D bβ μ β N (βt N (ξ N ω).ofLp) = ∑ k ∈ D.K N, ∑ l,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ *
        ((Qc (cTrue D μ N) *ᵥ gradm D bβ N μ (βt N (ξ N ω).ofLp) k) l - aE D bβ N μ β k l)) ^ 2 := rfl
  rw [← hR', ← hDet] at hsp
  rw [abs_of_nonneg h0]
  refine hsp.trans ((le_of_sub_nonneg ?_).trans (le_abs_self _))
  nlinarith [hR]

end Microergodic.C5b
