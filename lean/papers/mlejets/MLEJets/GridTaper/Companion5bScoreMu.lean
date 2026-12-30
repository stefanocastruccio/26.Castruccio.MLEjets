import MLEJets.GridTaper.Companion5bMuRate
/-!
# Companion Theorem 5(b), step (b): the score of the pilot fit at the truth

* `sE_isBigOP`: the oracle score `s^e_N = O_P(1)` (from the oracle CLT and `H̃_N → G_{e,c}`);
* `scoreMu_true_eq`: `ŝ_μ(β)_j = s^e_{N,j}` for `j ≤ J` (the pilot score at the truth is the `μ`-block of the oracle
  score);
* **`scoreMu_rate_of_diff`**: `ŝ_μ(β̃) - ŝ_μ(β) = O_P(N^a)` (`0 ≤ a < d/2`) ⇒ `ŝ_μ(β̃) = O_P(N^a)`;
* **`thm5b'_of_HB_scoreMuDiff`**: `Thm5b'` from HB, the score increment of the pilot fit and the score half of HS0.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **The oracle score is tight**: `s^e_N = O_P(1)`. -/
theorem sE_isBigOP (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsBigOP P atTop (fun N ω => sE D bβ μ β N (ξ N ω).ofLp) 1 := by
  set G := gridGec (eβ β) (ℓ β 0) β γ D.c
  have H := lamRegInputs_of R Mo A
  have W := pgramInputsW_aE R Mo A H
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 W.gram_posDef.det_pos.ne'
  obtain ⟨Y, hY⟩ : ∃ Y : EuclideanSpace ℝ (Fin (J + 2)) → EuclideanSpace ℝ (Fin (J + 2)),
      HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • G⁻¹))
        (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • G⁻¹)) :=
    ⟨id, HasLaw.id⟩
  have hO := oracleE_clt R Mo A H ξ hξ hY
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (J + 2) => ℝ)).toContinuousLinearMap
  have hOb : AsymptoticStats.IsBigOP P atTop (fun N ω => (oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp) 1 :=
    (AsymptoticStats.TendstoInDistribution.isBigOP_one hO).clm L
  have hev : ∀ᶠ N in atTop, (∀ j, 0 < gramDiag (D.K N) (aE D bβ N μ β) j) ∧
      IsUnit (gramOn (D.K N) (aE D bβ N μ β)).det ∧ IsUnit (normGram (D.K N) (aE D bβ N μ β)).det := by
    have hdet : Tendsto (fun N => (normGram (D.K N) (aE D bβ N μ β)).det) atTop (𝓝 G.det) :=
      ((continuous_id.matrix_det).tendsto G).comp H.normGram_tendsto
    filter_upwards [W.eventually_diag_pos, W.eventually_isUnit, hdet.eventually_ne hGu.ne_zero]
      with N h1 h2 h3
    exact ⟨h1, h2, isUnit_iff_ne_zero.2 h3⟩
  have hNb : IsBigOP P atTop (fun N (_ : Ω N) => toPi (normGram (D.K N) (aE D bβ N μ β))) 1 := by
    refine isBigOP_of_isBigO ?_
    have ht : Tendsto (fun N => toPi (normGram (D.K N) (aE D bβ N μ β))) atTop (𝓝 (toPi G)) :=
      continuous_toPi.continuousAt.tendsto.comp H.normGram_tendsto
    exact ht.isBigO_one (F := ℝ)
  have := hNb.of_norm_le_mul (W := fun N ω => sE D bβ μ β N (ξ N ω).ofLp) hOb ((J + 2 : ℕ) : ℝ) ?_
  · simpa using this
  filter_upwards [hev] with N hN ω
  have e := oracle_score_form D bβ μ β N (ξ N ω).ofLp hN.2.1 hN.1
  have e' : sE D bβ μ β N (ξ N ω).ofLp =
      normGram (D.K N) (aE D bβ N μ β) *ᵥ (oracleNorm D bβ μ β N (ξ N ω).ofLp).ofLp := by
    rw [e, mulVec_mulVec, mul_nonsing_inv _ hN.2.2, one_mulVec]
  rw [e']
  exact_mod_cast norm_mulVec_le_pi _ _

/-- `aE_k ⬝ (μ, 0) = a_k ⬝ μ`. -/
lemma aE_dot_snoc (N : ℕ) (m : Fin d → ℤ) :
    aE D bβ N μ β m ⬝ᵥ snoc μ 0 = (withBasis D (bβ β)).a N m ⬝ᵥ μ := by
  simp only [dotProduct, Fin.sum_univ_castSucc, aE_castSucc, snoc_castSucc, snoc_last, mul_zero, add_zero]

/-- **The pilot score at the truth is the `μ`-block of the oracle score.** -/
lemma scoreMu_true_eq (N : ℕ) (y : Fin (D.n N) → ℝ) (j : Fin (J + 1)) :
    scoreMu D bβ μ β N β y j = sE D bβ μ β N y j.castSucc := by
  simp only [scoreMu, sE, invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    aE_dot_snoc, aE_castSucc, gramDiag_aE_castSucc]
  rfl

/-- **`ŝ_μ(β̃) = O_P(N^a)` from the increment** `ŝ_μ(β̃) - ŝ_μ(β) = O_P(N^a)`, `0 ≤ a`. -/
theorem scoreMu_rate_of_diff (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hdiff : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      scoreMu D bβ μ β N β (ξ N ω).ofLp) (fun N => Nh D N ^ a)) :
    IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (fun N => Nh D N ^ a) := by
  have hs : IsBigOP P atTop (fun N ω => scoreMu D bβ μ β N β (ξ N ω).ofLp) 1 :=
    (sE_isBigOP R Mo A ξ hξ).of_norm_le 1 (Eventually.of_forall fun N ω => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      rw [scoreMu_true_eq]
      exact norm_le_pi_norm _ _)
  have h1 : (1 : ℕ → ℝ) =O[atTop] (fun N => Nh D N ^ a) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [(Nh_tendsto Mo).eventually_ge_atTop 1] with N hN
    rw [Pi.one_apply, norm_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.one_le_rpow hN ha
  have := hdiff.add (hs.trans_isBigO h1)
  simpa using this

/-- **`Thm5b'` from HB, the increment of the pilot score, and the score half of HS0.** -/
theorem thm5b'_of_HB_scoreMuDiff
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HSμ : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        ∃ a, 0 ≤ a ∧ a < (d : ℝ) / 2 ∧ IsBigOP P atTop
          (fun N ω => scoreMu D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
            scoreMu D bβ μ β N β (ξ N ω).ofLp) (fun N => Nh D N ^ a))
    (HSs : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        IsLittleOP P atTop (fun N ω => scT0 D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi := by
  refine thm5b'_of_HB_scoreMu HB (fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ => ?_) HSs
  obtain ⟨a, ha0, ha, h⟩ := HSμ R Mo A Ω mΩ P ξ hξ βt hβm hβ
  exact ⟨a, ha, scoreMu_rate_of_diff R Mo A ξ hξ βt ha0 h⟩

/-- **The mean periodogram** (for the increment `(Δμ)`): `E|X^h_k|² = B^h(f)(k)`. -/
theorem integral_pgram_eq (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (N : ℕ) (k : Fin d → ℤ) :
    ∫ ω, Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) ∂(P N) =
      gridB f D.χ (D.h N) (D.t N) (freqPt D.L k) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (D.n N)) => Complex.normSq (coefVal (D.w N k) x.ofLp) :=
    continuous_normSq_coefVal (D.w N k)
  have e := (hξ N).integral_comp hc.aestronglyMeasurable
  simp only [Function.comp_def] at e
  have hS : (D.S f N).PosSemidef := Mo.pgramInputs.posSemidef N
  rw [e, integral_normSq_coefVal hS]
  rfl

/-- **The mean periodogram is bounded by the envelope**: `E|X^h_k|² ≤ C(1+|k|)^{-2β}` on `𝒦_N`, small `h`. -/
theorem integral_pgram_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    ∃ C, 0 ≤ C ∧ ∀ N, D.h N ≤ min 1 ((2 - D.c) * π) → ∀ k ∈ D.K N,
      ∫ ω, Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) ∂(P N) ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * β)) := by
  obtain ⟨c₁, c₂, hc₁, hf⟩ := Mo.density.asymp
  obtain ⟨C, hC0, hC⟩ := Mo.gridB_upper Mo.two_beta
  have hint : Integrable f := Mo.density.integrable Mo.two_beta
  have hfb : ∀ ω, |f ω| ≤ |c₂| * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    have h0 : 0 ≤ f ω := le_trans (by positivity) (hf ω).1
    rw [abs_of_nonneg h0]
    exact (hf ω).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  refine ⟨|c₂| * C, by positivity, fun N hN k hk => ?_⟩
  rw [integral_pgram_eq Mo ξ hξ N k]
  exact (le_abs_self _).trans (hC N hN f |c₂| hint hfb (freqPt D.L k) (Mo.norm_freq_le hk))

end Microergodic.C5b
