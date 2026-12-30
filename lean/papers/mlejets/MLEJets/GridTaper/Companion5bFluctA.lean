import MLEJets.GridTaper.Companion5bFluctLin
/-!
# Companion Theorem 5(b), HSs step (d), part (A): the second-order Taylor reduction

(supplement `app:unknownbeta`, Proposition `onestep`, step (d).)

The fluctuation term `S_A(b) = D^{-1/2}∑_k e_k w_k(b)` vanishes at `b = β`. Abstractly, for coefficient functions
`F_{N,k}` with `F_{N,k}(β) = 0`, derivatives `F¹, F²` on the pilot window `|x-β| ≤ |r_N|` and `|F²| ≤ W_{N,k}` there:

* `isLittleOP_of_integral_tendsto` (general, Markov): `X ≥ 0`, `E X_N → 0` gives `X_N = o_P(1)`;
* **`taylorLin_littleOP`** (general): `∑_k e_k F_{N,k}(β̃) = o_P(1)` from
  - the pilot rate `β̃ - β = o_P(r_N)`;
  - the first-order linear statistic `∑_k F¹_{N,k}(β)e_k = O_P(s_N)` with `r_Ns_N = O(1)`
    (supplied by `linStat_eK_isBigOP` for the oracle residuals);
  - the second-order term `r_N²∑_k|e_k|W_{N,k} = o_P(1)`
    (supplied by `isLittleOP_of_integral_tendsto` from `r_N²E∑_k|e_k|W_{N,k} → 0`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology ENNReal

noncomputable section

namespace Microergodic.C5b

/-- **Markov for `o_P(1)`**: nonnegative `X_N` with `E X_N → 0` is `o_P(1)`. -/
theorem isLittleOP_of_integral_tendsto {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, Ω N → ℝ}
    (hX0 : ∀ N ω, 0 ≤ X N ω) (hint : ∀ N, Integrable (X N) (P N))
    (hE : Tendsto (fun N => ∫ ω, X N ω ∂(P N)) atTop (𝓝 0)) : IsLittleOP P atTop X 1 := by
  intro ε hε
  have key : ∀ N, P N {ω | ε * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω‖} ≤
      ENNReal.ofReal ((∫ ω, X N ω ∂(P N)) / ε) := by
    intro N
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hX0 N)) (hint N) ε
    have hsub : {ω | ε * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω‖} ⊆ {ω | ε ≤ X N ω} := fun ω hω => by
      simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hX0 N ω)] at hω ⊢
      exact hω.le
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hε, mul_comm]
    exact hm
  refine tendsto_zero_of_eventually_le ?_ (Eventually.of_forall key)
  have : Tendsto (fun N => (∫ ω, X N ω ∂(P N)) / ε) atTop (𝓝 0) := by
    simpa using hE.div_const ε
  simpa using ENNReal.tendsto_ofReal this

/-- **The second-order Taylor reduction of a `b`-indexed linear statistic** (general). -/
theorem taylorLin_littleOP {ι : Type*} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} (K : ℕ → Finset ι) (e : ∀ N, Ω N → ι → ℝ) (X : ∀ N, Ω N → ℝ)
    {β : ℝ} {r s : ℕ → ℝ} (F F1 F2 : ℕ → ι → ℝ → ℝ) (W : ℕ → ι → ℝ)
    (hX : IsLittleOP P atTop (fun N ω => X N ω - β) r)
    (hF0 : ∀ N, ∀ k ∈ K N, F N k β = 0)
    (hF : ∀ N, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → HasDerivAt (F N k) (F1 N k x) x)
    (hF1 : ∀ N, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → HasDerivAt (F1 N k) (F2 N k x) x)
    (hW : ∀ N, ∀ k ∈ K N, ∀ x, |x - β| ≤ |r N| → |F2 N k x| ≤ W N k)
    (hlin : IsBigOP P atTop (fun N ω => ∑ k ∈ K N, F1 N k β * e N ω k) s)
    (hrs : (fun N => r N * s N) =O[atTop] (1 : ℕ → ℝ))
    (hquad : IsLittleOP P atTop (fun N ω => r N ^ 2 * ∑ k ∈ K N, |e N ω k| * W N k) 1) :
    IsLittleOP P atTop (fun N ω => ∑ k ∈ K N, e N ω k * F N k (X N ω)) 1 := by
  set A : ∀ N, Set (Ω N) := fun N => {ω | |X N ω - β| ≤ |r N|}
  have hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_le (hX 1 one_pos) (Eventually.of_forall fun N => measure_mono fun ω hω => ?_)
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, one_mul, Real.norm_eq_abs] at hω ⊢
    exact hω
  set Y1 : ∀ N, Ω N → ℝ := fun N ω => |X N ω - β| * |∑ k ∈ K N, F1 N k β * e N ω k|
  have hY1 : IsLittleOP P atTop Y1 1 := by
    have h := hX.of_norm_le_mul (W := Y1) hlin 1 (Eventually.of_forall fun N ω => by
      simp only [Y1, Real.norm_eq_abs, one_mul, abs_mul, abs_abs]; exact le_rfl)
    have h' := h.trans_isBigO (s := (1 : ℕ → ℝ)) hrs
    exact h'
  have hY := hY1.add hquad
  refine isLittleOP_of_abs_le_on A hA (Eventually.of_forall fun N ω hω => ?_) hY
  simp only [A, Set.mem_ofPred_eq] at hω
  set b := X N ω
  have hwin : ∀ x ∈ uIcc β b, |x - β| ≤ |r N| := fun x hx =>
    (abs_sub_left_of_mem_uIcc hx).trans hω
  have htay : ∀ k ∈ K N, |F N k b - (b - β) * F1 N k β| ≤ W N k * (b - β) ^ 2 := fun k hk => by
    have h := taylor2_abs_le (f := F N k) (g := F1 N k) (k := F2 N k) (a := β) (b := b) (M := W N k)
      (fun x hx => hF N k hk x (hwin x hx)) (fun x hx => hF1 N k hk x (hwin x hx))
      (fun x hx => hW N k hk x (hwin x hx))
    rwa [hF0 N k hk, sub_zero] at h
  have hb2 : (b - β) ^ 2 ≤ r N ^ 2 := by rw [← sq_abs, ← sq_abs (r N)]; gcongr
  have hdec : ∑ k ∈ K N, e N ω k * F N k b = (b - β) * ∑ k ∈ K N, F1 N k β * e N ω k +
      ∑ k ∈ K N, e N ω k * (F N k b - (b - β) * F1 N k β) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hW0 : ∀ k ∈ K N, 0 ≤ W N k := fun k hk =>
    (abs_nonneg _).trans (hW N k hk β (by simp))
  rw [hdec]
  refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  calc |e N ω k| * |F N k b - (b - β) * F1 N k β| ≤ |e N ω k| * (W N k * (b - β) ^ 2) :=
        mul_le_mul_of_nonneg_left (htay k hk) (abs_nonneg _)
    _ ≤ |e N ω k| * (W N k * r N ^ 2) := by gcongr; exact hW0 k hk
    _ = _ := by ring

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- The residuals are integrable. -/
lemma integrable_eK {Ω' : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω' N)}
    {P : (N : ℕ) → Measure (Ω' N)} [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω' N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (N : ℕ) (m : Fin d → ℤ) :
    Integrable (fun ω => eK D bβ μ β N (ξ N ω).ofLp m) (P N) := by
  have hi : Integrable (fun ω => Complex.normSq (coefVal (D.w N m) (ξ N ω).ofLp)) (P N) :=
    (hξ N).integrable_fun_comp ((memLp_normSq_coefVal (D.S f N) (D.w N m)).integrable one_le_two)
  simp only [eK_eq]
  exact (hi.div_const _).sub (integrable_const _)

/-- **`E|e_k| ≤ C`** uniformly on `𝒦_N`. -/
theorem integral_abs_eK_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    ∃ C, 0 ≤ C ∧ ∀ N, ∀ k ∈ D.K N, ∫ ω, |eK D bβ μ β N (ξ N ω).ofLp k| ∂(P N) ≤ C := by
  have P0 := Mo.pgramInputs
  obtain ⟨E, hE0, hE⟩ := P0.eps_bdd
  obtain ⟨A, hA⟩ := P0.regressor_bdd
  set B0 := (withBasis D (bβ β)).B0
  set M := |μ 0| * (1 + E)
  set Ca := |A| * ∑ j, |μ j|
  refine ⟨M + Ca, by positivity, fun N k hk => ?_⟩
  have hS : (D.S f N).PosSemidef := P0.posSemidef N
  have hB := P0.B0_ne N k hk
  have hμ := P0.mu0_ne
  have hi : Integrable (fun ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp)) (P N) :=
    (hξ N).integrable_fun_comp ((memLp_normSq_coefVal (D.S f N) (D.w N k)).integrable one_le_two)
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (D.n N)) => Complex.normSq (coefVal (D.w N k) x.ofLp) :=
    continuous_normSq_coefVal (D.w N k)
  have eI : ∫ ω, Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) ∂(P N) = coefVar (D.S f N) (D.w N) k := by
    have e := (hξ N).integral_comp hc.aestronglyMeasurable
    simp only [Function.comp_def] at e
    rw [e, integral_normSq_coefVal hS]; rfl
  have hvB : |coefVar (D.S f N) (D.w N) k / B0 N k| ≤ M := by
    have e : coefVar (D.S f N) (D.w N) k / B0 N k =
        μ 0 * (1 + epsC (D.S f N) (D.w N) (B0 N) (μ 0) k) := by
      simp only [epsC]; field_simp; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have : |epsC (D.S f N) (D.w N) (B0 N) (μ 0) k| ≤ E := hE N k hk
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hv0 : 0 ≤ coefVar (D.S f N) (D.w N) k := (P0.var_pos N k hk).le
  have haμ : |(withBasis D (bβ β)).a N k ⬝ᵥ μ| ≤ Ca := by
    simp only [dotProduct, Ca, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hA N k hk j).trans (le_abs_self _)) (abs_nonneg _)
  have hpt : ∀ ω, |eK D bβ μ β N (ξ N ω).ofLp k| ≤
      Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / |B0 N k| + Ca := fun ω => by
    rw [eK_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ haμ)
    rw [abs_div, abs_of_nonneg (Complex.normSq_nonneg _)]
  calc ∫ ω, |eK D bβ μ β N (ξ N ω).ofLp k| ∂(P N)
      ≤ ∫ ω, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / |B0 N k| + Ca) ∂(P N) :=
        integral_mono (integrable_eK ξ hξ N k).abs ((hi.div_const _).add (integrable_const _)) hpt
    _ = coefVar (D.S f N) (D.w N) k / |B0 N k| + Ca := by
        rw [integral_add (hi.div_const _) (integrable_const _), integral_div, eI, integral_const,
          probReal_univ, one_smul]
    _ ≤ M + Ca := by
        gcongr
        rw [← abs_of_nonneg hv0, ← abs_div]; exact hvB

/-- **The second-order term for the oracle residuals** (Markov): `W ≥ 0` deterministic with
`r_N²∑_k W_{N,k} → 0` gives `r_N²∑_k|e_k|W_{N,k} = o_P(1)`. -/
theorem quad_eK_littleOP (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (r : ℕ → ℝ) (W : ℕ → (Fin d → ℤ) → ℝ) (hW0 : ∀ N, ∀ k ∈ D.K N, 0 ≤ W N k)
    (hW : Tendsto (fun N => r N ^ 2 * ∑ k ∈ D.K N, W N k) atTop (𝓝 0)) :
    IsLittleOP P atTop (fun N ω => r N ^ 2 * ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * W N k) 1 := by
  obtain ⟨C, hC0, hC⟩ := integral_abs_eK_le Mo ξ hξ
  refine isLittleOP_of_integral_tendsto (fun N ω => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun k hk => mul_nonneg (abs_nonneg _) (hW0 N k hk)))
    (fun N => (integrable_finsetSum _ fun k _ => (integrable_eK ξ hξ N k).abs.mul_const _).const_mul _) ?_
  have hE : ∀ N, ∫ ω, r N ^ 2 * ∑ k ∈ D.K N, |eK D bβ μ β N (ξ N ω).ofLp k| * W N k ∂(P N) =
      r N ^ 2 * ∑ k ∈ D.K N, (∫ ω, |eK D bβ μ β N (ξ N ω).ofLp k| ∂(P N)) * W N k := by
    intro N
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (integrable_eK ξ hξ N k).abs.mul_const _]
    simp only [integral_mul_const]
  simp only [hE]
  refine squeeze_zero (fun N => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k hk =>
    mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (hW0 N k hk))) (fun N => ?_) (by simpa using hW.const_mul C)
  calc r N ^ 2 * ∑ k ∈ D.K N, (∫ ω, |eK D bβ μ β N (ξ N ω).ofLp k| ∂(P N)) * W N k
      ≤ r N ^ 2 * ∑ k ∈ D.K N, C * W N k := by
        gcongr with k hk
        · exact hW0 N k hk
        · exact hC N k hk
    _ = C * (r N ^ 2 * ∑ k ∈ D.K N, W N k) := by rw [← Finset.mul_sum]; ring


/-- **Part (A) of step (d), coordinatewise**: `(D^{-1/2}∑_k e_k w_k(β̃))_l = o_P(1)` from the pilot rate and the
deterministic inputs on `x ↦ w_k(x)_l` on the pilot window: derivatives `w¹, w²`, the first-order mass
`∑_k(D_ll^{-1/2}w¹_k(β))² ≤ s_N²` with `r_Ns_N = O(1)`, and `|w²| ≤ W` with `r_N²D_ll^{-1/2}∑_kW_{N,k} → 0`. -/
theorem flucA_coord_littleOP (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hβ : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D)) (l : Fin (J + 2))
    (w1 w2 : ℕ → (Fin d → ℤ) → ℝ → ℝ) (W : ℕ → (Fin d → ℤ) → ℝ) (s : ℕ → ℝ)
    (hd1 : ∀ N, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      HasDerivAt (fun b => wK D bβ μ β N b k l) (w1 N k x) x)
    (hd2 : ∀ N, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| → HasDerivAt (w1 N k) (w2 N k x) x)
    (hW : ∀ N, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| → |w2 N k x| ≤ W N k)
    (hs : ∀ᶠ N in atTop, 0 < s N)
    (hs1 : ∀ᶠ N in atTop, ∑ k ∈ D.K N,
      ((Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * w1 N k β) ^ 2 ≤ s N ^ 2)
    (hrs : (fun N => pilotRateH D N * s N) =O[atTop] (1 : ℕ → ℝ))
    (hW2 : Tendsto (fun N => pilotRateH D N ^ 2 * ∑ k ∈ D.K N,
      (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹ * W N k) atTop (𝓝 0)) :
    IsLittleOP P atTop (fun N ω => (invSqrtD (D.K N) (aE D bβ N μ β) *ᵥ
      ∑ m ∈ D.K N, eK D bβ μ β N (ξ N ω).ofLp m • wK D bβ μ β N (βt N (ξ N ω).ofLp) m) l) 1 := by
  set c : ℕ → ℝ := fun N => (Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) l))⁻¹
  have hc0 : ∀ N, 0 ≤ c N := fun N => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hW0 : ∀ N, ∀ k ∈ D.K N, 0 ≤ W N k := fun N k hk =>
    (abs_nonneg _).trans (hW N k hk β (by simp))
  have hlin := linStat_eK_isBigOP Mo ξ hξ (fun N k => c N * w1 N k β) s hs hs1
  have hquad := quad_eK_littleOP Mo ξ hξ (pilotRateH D) (fun N k => c N * W N k)
    (fun N k hk => mul_nonneg (hc0 N) (hW0 N k hk)) hW2
  have h := taylorLin_littleOP (D.K) (fun N ω k => eK D bβ μ β N (ξ N ω).ofLp k)
    (fun N ω => βt N (ξ N ω).ofLp) (fun N k x => c N * wK D bβ μ β N x k l)
    (fun N k x => c N * w1 N k x) (fun N k x => c N * w2 N k x) (fun N k => c N * W N k) hβ
    (fun N k _ => by simp [wK_true Mo N k])
    (fun N k hk x hx => (hd1 N k hk x hx).const_mul (c N))
    (fun N k hk x hx => (hd2 N k hk x hx).const_mul (c N))
    (fun N k hk x hx => by rw [abs_mul, abs_of_nonneg (hc0 N)]; exact mul_le_mul_of_nonneg_left (hW N k hk x hx) (hc0 N))
    (by simpa only [mul_comm] using hlin) hrs (by simpa only [mul_comm] using hquad)
  refine h.congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, c]
  exact Finset.sum_congr rfl fun k _ => by ring

end Microergodic.C5b
