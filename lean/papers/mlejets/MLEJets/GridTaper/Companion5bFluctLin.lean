import MLEJets.GridTaper.Companion5bSharpB3
import AsymptoticStats.Rates.Chebyshev
/-!
# Companion Theorem 5(b), HSs step (d): deterministic-coefficient linear statistics of the residuals

(supplement `app:unknownbeta`, Proposition `onestep`, step (d): "a linear statistic of the residuals with
deterministic weights; its variance is bounded by Lemma `lem:loc`, its mean by (C3)".)

For the oracle residual `e_k = |X_k|²/B_0(k;β) - a_kᵀμ` (`eK`), write `e_k = ξ_k + ϱ_k` with `ϱ_k = E e_k`:

* `eK_eq`: `e_k` is affine in the periodogram;
* `integral_eK_eq`: `E e_k = v_k/B_0(k) - a_kᵀμ` (the bias `ϱ_k`);
* **`bias_eK_le`** ((C3) for the residuals): `|E e_k| ≤ η_k` with `∑_k η_k² < ∞` (from `PgramInputs.remainder`;
  the paper's `|ϱ_k| ≤ C|k|^{-γ'}`, `2γ' > d`, is the square-summable envelope);
* **`linStat_eK_isBigOP`**: for deterministic weights `c_{N,k}` with `∑_k c_{N,k}² ≤ s_N²`,
  `∑_k c_{N,k}e_k = O_P(s_N)` (variance by `var_lin_pgram_le` + `loc_rowSum` + (C2), mean by (C3) and
  Cauchy–Schwarz, then Chebyshev `isBigOP_of_variance_le'`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `e_k = |X_k|²/B_0(k;β) - a_kᵀμ`. -/
lemma eK_eq (N : ℕ) (y : Fin (D.n N) → ℝ) (m : Fin d → ℤ) :
    eK D bβ μ β N y m = Complex.normSq (coefVal (D.w N m) y) / (withBasis D (bβ β)).B0 N m -
      (withBasis D (bβ β)).a N m ⬝ᵥ μ := by
  simp only [eK, Zk, aE_dot_snoc]; rfl

/-- **The bias of the residual**: `E e_k = v_k/B_0(k) - a_kᵀμ`. -/
lemma integral_eK_eq (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (N : ℕ) (m : Fin d → ℤ) :
    ∫ ω, eK D bβ μ β N (ξ N ω).ofLp m ∂(P N) =
      coefVar (D.S f N) (D.w N) m / (withBasis D (bβ β)).B0 N m - (withBasis D (bβ β)).a N m ⬝ᵥ μ := by
  have hS : (D.S f N).PosSemidef := Mo.pgramInputs.posSemidef N
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (D.n N)) => Complex.normSq (coefVal (D.w N m) x.ofLp) :=
    continuous_normSq_coefVal (D.w N m)
  have hi : Integrable (fun ω => Complex.normSq (coefVal (D.w N m) (ξ N ω).ofLp)) (P N) :=
    (hξ N).integrable_fun_comp ((memLp_normSq_coefVal (D.S f N) (D.w N m)).integrable one_le_two)
  have e := (hξ N).integral_comp hc.aestronglyMeasurable
  simp only [Function.comp_def] at e
  simp only [eK_eq]
  rw [integral_sub (hi.div_const _) (integrable_const _), integral_div, e, integral_normSq_coefVal hS,
    integral_const, probReal_univ, one_smul]
  rfl

/-- **(C3) for the residuals**: `|E e_k| ≤ η_k` on `𝒦_N` with `∑_k η_k² < ∞`. -/
theorem bias_eK_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    ∃ η : (Fin d → ℤ) → ℝ, (Summable fun k => η k ^ 2) ∧
      ∀ N, ∀ k ∈ D.K N, |∫ ω, eK D bβ μ β N (ξ N ω).ofLp k ∂(P N)| ≤ η k := by
  obtain ⟨η, hη, hr⟩ := Mo.pgramInputs.remainder
  exact ⟨η, hη, fun N k hk => by rw [integral_eK_eq Mo ξ hξ N k]; exact hr N k hk⟩

/-- **Linear statistics of the residuals with deterministic weights**: `∑_k c_{N,k}² ≤ s_N²` (`s_N > 0`)
gives `∑_k c_{N,k}e_k = O_P(s_N)`. -/
theorem linStat_eK_isBigOP (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (c : ℕ → (Fin d → ℤ) → ℝ) (s : ℕ → ℝ) (hs : ∀ᶠ N in atTop, 0 < s N)
    (hcs : ∀ᶠ N in atTop, ∑ k ∈ D.K N, c N k ^ 2 ≤ s N ^ 2) :
    IsBigOP P atTop (fun N ω => ∑ k ∈ D.K N, c N k * eK D bβ μ β N (ξ N ω).ofLp k) s := by
  have P0 := Mo.pgramInputs
  obtain ⟨η, hη, hrem⟩ := P0.remainder
  obtain ⟨E, hE0, hE⟩ := P0.eps_bdd
  obtain ⟨ρ, hρ⟩ := P0.loc_rowSum
  set B0 := (withBasis D (bβ β)).B0
  set g : ∀ N, EuclideanSpace ℝ (Fin (D.n N)) → ℝ := fun N x =>
    ∑ k ∈ D.K N, (c N k / B0 N k) * Complex.normSq (coefVal (D.w N k) x.ofLp)
  set Z : ∀ N, Ω N → ℝ := fun N ω => g N (ξ N ω)
  set T := ∑' k, η k ^ 2
  set M := |μ 0| * (1 + E)
  have hgc : ∀ N, Continuous (g N) := fun N =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_normSq_coefVal (D.w N k))
  have hgL : ∀ N, MemLp (g N) 2 (multivariateGaussian 0 (D.S f N)) := fun N =>
    memLp_sum_normSq_coefVal (D.S f N) (D.K N) (fun k => c N k / B0 N k) (D.w N)
  have hZ2 : ∀ N, MemLp (Z N) 2 (P N) := fun N => (hξ N).memLp_comp (hgL N)
  -- `|v_k/B_0(k)| ≤ M` (from (C2))
  have hvB : ∀ N, ∀ k ∈ D.K N, |coefVar (D.S f N) (D.w N) k / B0 N k| ≤ M := by
    intro N k hk
    have hB := P0.B0_ne N k hk
    have hμ := P0.mu0_ne
    have e : coefVar (D.S f N) (D.w N) k / B0 N k =
        μ 0 * (1 + epsC (D.S f N) (D.w N) (B0 N) (μ 0) k) := by
      simp only [epsC]; field_simp; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have : |epsC (D.S f N) (D.w N) (B0 N) (μ 0) k| ≤ E := hE N k hk
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  -- variance
  have hV : ∀ᶠ N in atTop, Var[Z N; P N] ≤ (4 * |ρ| * M ^ 2) * s N ^ 2 := by
    filter_upwards [hcs] with N hN
    have hS : (D.S f N).PosSemidef := P0.posSemidef N
    have e : Var[Z N; P N] = Var[g N; multivariateGaussian 0 (D.S f N)] := by
      rw [← (hξ N).map_eq, variance_map ((hgc N).measurable.aemeasurable) (hξ N).aemeasurable]
      rfl
    rw [e]
    refine (var_lin_pgram_le hS (D.K N) (D.w N) (fun k => c N k / B0 N k) (P0.var_pos N) (hρ N)).trans ?_
    have hsum : ∑ k ∈ D.K N, (c N k / B0 N k * coefVar (D.S f N) (D.w N) k) ^ 2 ≤
        M ^ 2 * ∑ k ∈ D.K N, c N k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have e2 : (c N k / B0 N k * coefVar (D.S f N) (D.w N) k) ^ 2 =
          c N k ^ 2 * (coefVar (D.S f N) (D.w N) k / B0 N k) ^ 2 := by ring
      rw [e2, mul_comm (M ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hvB N k hk) 2
    have h0 : 0 ≤ ∑ k ∈ D.K N, (c N k / B0 N k * coefVar (D.S f N) (D.w N) k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc 4 * (ρ * ∑ k ∈ D.K N, (c N k / B0 N k * coefVar (D.S f N) (D.w N) k) ^ 2)
        ≤ 4 * (|ρ| * (M ^ 2 * ∑ k ∈ D.K N, c N k ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (mul_le_mul_of_nonneg_right (le_abs_self ρ) h0).trans
            (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
      _ ≤ 4 * (|ρ| * (M ^ 2 * s N ^ 2)) := by gcongr
      _ = _ := by ring
  have hcheb := isBigOP_of_variance_le' Z hZ2 s hs hV
  -- the mean
  have hmean : ∀ N, ∫ x, Z N x ∂(P N) =
      ∑ k ∈ D.K N, c N k / B0 N k * coefVar (D.S f N) (D.w N) k := by
    intro N
    have hS : (D.S f N).PosSemidef := P0.posSemidef N
    have e := (hξ N).integral_comp (hgc N).aestronglyMeasurable
    simp only [Function.comp_def] at e
    simp only [Z]
    rw [e]
    simp only [g]
    rw [integral_finsetSum _ fun k _ =>
      ((memLp_normSq_coefVal (D.S f N) (D.w N k)).integrable one_le_two).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_normSq_coefVal hS]
    rfl
  set dN : ℕ → ℝ := fun N => ∑ k ∈ D.K N, c N k *
    (coefVar (D.S f N) (D.w N) k / B0 N k - (withBasis D (bβ β)).a N k ⬝ᵥ μ)
  have hd : dN =O[atTop] s := by
    refine Asymptotics.IsBigO.of_bound (Real.sqrt T) ?_
    filter_upwards [hcs, hs] with N hN hsN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsN]
    have hηK : ∑ k ∈ D.K N, (coefVar (D.S f N) (D.w N) k / B0 N k -
        (withBasis D (bβ β)).a N k ⬝ᵥ μ) ^ 2 ≤ T := by
      refine le_trans (Finset.sum_le_sum fun k hk => ?_) (hη.sum_le_tsum _ fun k _ => sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hrem N k hk) 2
    calc |dN N| ≤ Real.sqrt (∑ k ∈ D.K N, c N k ^ 2) * Real.sqrt (∑ k ∈ D.K N,
          (coefVar (D.S f N) (D.w N) k / B0 N k - (withBasis D (bβ β)).a N k ⬝ᵥ μ) ^ 2) :=
          abs_sum_mul_le_sqrt _ _ _
      _ ≤ s N * Real.sqrt T := by
          gcongr
          exact Real.sqrt_le_sqrt hN |>.trans_eq (Real.sqrt_sq hsN.le)
      _ = _ := by ring
  have hdet := isBigOP_of_isBigO (P := P) hd
  refine (hcheb.add hdet).congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  rw [hmean N]
  simp only [Z, g, dN, eK_eq, mul_sub, Finset.sum_sub_distrib]
  have : ∀ k ∈ D.K N, c N k * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / B0 N k) =
      c N k / B0 N k * Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) := fun k _ => by ring
  have this' : ∀ k ∈ D.K N, c N k * (coefVar (D.S f N) (D.w N) k / B0 N k) =
      c N k / B0 N k * coefVar (D.S f N) (D.w N) k := fun k _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_congr rfl this']
  ring

end Microergodic.C5b
