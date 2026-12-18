import GaussianLean.Densities.GaussDensAffinity
import MLEJets.PropFar
import MLEJets.AffinityEigen

/-!
# The affinity bounds of the far region, at the level of measures

Uses the Gaussian density library (`R2Density*`) to discharge the measure-theoretic steps of `lem:far-affinity`,
`lem:nlaffinity` and `prop:far`.

* `gaussDens_eq_mvGaussianPDFReal`, `withDensity_gaussDens`: the formula `gaussDens` of `L1AnalysisFar` is the density
  of `multivariateGaussian 0 S` (transported to `Fin n → ℝ`);
* `lintegral_sqrt_gaussDens`: the affinity of `gaussDens` densities equals `affinityDet`, and is at most the affinity of
  the laws of any statistic `W Y` (`W` with independent rows);
* `affinityDet_le_exp_Phi` (`lem:far-affinity`, measure part): `-log 𝒜 = ½ ∑ ζ(log μᵢ) ≥ Φ = ½ ∑ min{ζ(log μᵢ),1}`;
* `affinity_le_nlaffinity` (`lem:nlaffinity`, complete): the affinity between `N(0,Σ₀)` and `N(0,Σ⁺)` is at most
  `exp(-½(Φ₊ + Φ₋)) ≤ exp(-(c ∑ min{aᵢ²,1} - (81/32) m ε̄²))`;
* `prop_far_of_blocks` (`prop:far`): `eq:far-main` **without the hypothesis `hAff`** of `prop_far`, from the block
  hypotheses (FR2) on the statistic.

The first two items and `affinityDet_le_exp_Phi` are general and live in `GaussianLean.Densities.GaussDensAffinity`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Matrix Real WithLp Finset GaussianLean.Density
open scoped ENNReal

variable {n : ℕ}

/-! ### `lem:nlaffinity`: the two blocks combined -/

/-- **(FR2) on one block of the statistic.** A statistic `𝐗 = W Y ∈ ℝᵐ` (`W` with independent rows) and nominal
diagonals `d₀`, `d_g`. With `A₀ = W Σ₀ Wᵀ` (truth, noise included), `A_sig = W Σ_sig Wᵀ`, `A_n = W Σ_n Wᵀ`
(candidate signal and noise, `Σ⁺ = Σ_sig + Σ_n`), the hypotheses are (FR2) in Loewner form:
`(1 - ε̄) D₀ ≤ A₀ ≤ (1 + ε̄) D₀`, `(1 - ε) D_g ≤ A_sig ≤ (1 + ε) D_g`, `0 ≤ A_n ≤ ε' D₀`, `ε̄ = ε + ε'`. For a principal
block of the paper's `𝐗` these follow from (FR2) for `𝐗` (compressions preserve the Loewner order). -/
structure FarBlock (S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ) (ε ε' : ℝ) where
  /-- number of coordinates of the block -/
  m : ℕ
  /-- the block of the statistic -/
  W : Matrix (Fin m) (Fin n) ℝ
  hW : Function.Injective W.vecMul
  /-- nominal values under the truth -/
  d₀ : Fin m → ℝ
  /-- nominal values under the candidate -/
  dg : Fin m → ℝ
  hd₀ : ∀ i, 0 < d₀ i
  hdg : ∀ i, 0 < dg i
  hA₀u : ((1 + (ε + ε')) • diagonal d₀ - W * S₀ * Wᵀ).PosSemidef
  hA₀l : (W * S₀ * Wᵀ - (1 - (ε + ε')) • diagonal d₀).PosSemidef
  hsu : ((1 + ε) • diagonal dg - W * Ssig * Wᵀ).PosSemidef
  hsl : (W * Ssig * Wᵀ - (1 - ε) • diagonal dg).PosSemidef
  hn0 : (W * Sn * Wᵀ).PosSemidef
  hn : (ε' • diagonal d₀ - W * Sn * Wᵀ).PosSemidef

/-- Generalized eigenvalues of the pencil `(W Σ₀ Wᵀ, W (Σ_sig+Σ_n) Wᵀ)` of a block. -/
lemma FarBlock.exists_diag {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} {ε ε' : ℝ} (b : FarBlock S₀ Ssig Sn ε ε')
    (hS₀ : S₀.PosDef) (hSp : (Ssig + Sn).PosDef) :
    ∃ B : Matrix (Fin b.m) (Fin b.m) ℝ, IsUnit B ∧ B * (b.W * S₀ * b.Wᵀ) * Bᵀ = 1 ∧
      ∃ mu : Fin b.m → ℝ, (∀ i, 0 < mu i) ∧
        B * (b.W * Ssig * b.Wᵀ + b.W * Sn * b.Wᵀ) * Bᵀ = diagonal mu := by
  obtain ⟨B, hB, h₀, mu, hmu, h₁⟩ := exists_simultaneous_diag _ _ (posDef_mul_mul_transpose hS₀ b.hW)
    (posDef_mul_mul_transpose hSp b.hW)
  refine ⟨B, hB, h₀, mu, hmu, ?_⟩
  rw [← h₁]; congr 2; rw [Matrix.mul_add, Matrix.add_mul]

/-- **`lem:nlaffinity` (complete, measure level).** Let `Σ⁺ = Σ_sig + Σ_n` and two blocks of the statistic: `𝒦₊`
(`d₀ ≤ e d_g`, i.e. `x_k ≥ -1`) and `𝒦₋` (`d_g ≤ e⁻¹ d₀`, i.e. `x_k < -1`), both satisfying (FR2), `ε̄ = ε + ε' ≤ 1/20`.
Then the Hellinger affinity `𝒜` of `N(0,Σ₀)` and `N(0,Σ⁺)` satisfies
`-log 𝒜 ≥ ½(Φ₊ + Φ₋) ≥ c (∑_{𝒦₊} min{aᵢ², 1} + ∑_{𝒦₋} min{bⱼ², 1}) - (81/32)(m₊ + m₋) ε̄²`,
`aᵢ = log(d_g/d₀)ᵢ`, `bⱼ` arbitrary reals (in the paper the `x_k`), `c = ¼ min{1/18, ζ(½)}`. -/
theorem affinity_le_nlaffinity {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} {ε ε' : ℝ} (hS₀ : S₀.PosDef)
    (hSp : (Ssig + Sn).PosDef) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20)
    (bp bm : FarBlock S₀ Ssig Sn ε ε') (hplus : ∀ i, bp.d₀ i ≤ exp 1 * bp.dg i)
    (hminus : ∀ j, bm.dg j ≤ exp (-1) * bm.d₀ j) (b : Fin bm.m → ℝ) :
    ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Ssig + Sn) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-((1 / 4) * min (1 / 18) (zeta (1 / 2)) *
        (∑ i, min (Real.log (bp.dg i / bp.d₀ i) ^ 2) 1 + ∑ j, min (b j ^ 2) 1) -
        (81 / 32) * (bp.m + bm.m) * (ε + ε') ^ 2))) := by
  obtain ⟨Bp, hBp, hp0, mup, hmup, hpg⟩ := bp.exists_diag hS₀ hSp
  obtain ⟨Bm, hBm, hm0, mum, hmum, hmg⟩ := bm.exists_diag hS₀ hSp
  set Φp := (1 / 2) * ∑ i, min (zeta (Real.log (mup i))) 1
  set Φm := (1 / 2) * ∑ i, min (zeta (Real.log (mum i))) 1
  -- affinity ≤ that of each block ≤ `exp(-Φ±)`
  have hApos : ∀ (bb : FarBlock S₀ Ssig Sn ε ε'), (bb.W * (Ssig + Sn) * bb.Wᵀ) =
      bb.W * Ssig * bb.Wᵀ + bb.W * Sn * bb.Wᵀ := fun bb => by rw [Matrix.mul_add, Matrix.add_mul]
  have Ap : ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Ssig + Sn) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-Φp)) := by
    refine (lintegral_sqrt_gaussDens_le hS₀ hSp bp.W bp.hW).trans (ENNReal.ofReal_le_ofReal ?_)
    exact affinityDet_le_exp_Phi _ _ Bp (posDef_mul_mul_transpose hS₀ bp.hW) (posDef_mul_mul_transpose hSp bp.hW)
      mup hmup hp0 (by rw [hApos]; exact hpg)
  have Am : ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens (Ssig + Sn) x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-Φm)) := by
    refine (lintegral_sqrt_gaussDens_le hS₀ hSp bm.W bm.hW).trans (ENNReal.ofReal_le_ofReal ?_)
    exact affinityDet_le_exp_Phi _ _ Bm (posDef_mul_mul_transpose hS₀ bm.hW) (posDef_mul_mul_transpose hSp bm.hW)
      mum hmum hm0 (by rw [hApos]; exact hmg)
  -- block bounds
  have hp := nlaffinity_plus _ _ _ Bp hBp mup bp.d₀ bp.dg ε ε' h0 h0' (by linarith) bp.hd₀ bp.hdg hplus hmup hp0
    hpg bp.hA₀u bp.hA₀l bp.hsu bp.hsl bp.hn0 bp.hn
  have hm := (nlaffinity_minus _ _ _ Bm hBm mum bm.d₀ bm.dg ε ε' h0 h0' hε bm.hd₀ hminus hmum hm0 hmg bm.hA₀l
    bm.hsu bm.hn).2
  have hc := nlaffinity Φp Φm (ε + ε') (fun i => Real.log (bp.dg i / bp.d₀ i)) b hp hm
  -- `min(e^{-Φ₊}, e^{-Φ₋}) ≤ e^{-(Φ₊+Φ₋)/2}`
  have hmin : min (exp (-Φp)) (exp (-Φm)) ≤ exp (-((1 / 2) * (Φp + Φm))) := by
    rcases le_total Φp Φm with h | h
    · exact (min_le_right _ _).trans (exp_le_exp.2 (by linarith))
    · exact (min_le_left _ _).trans (exp_le_exp.2 (by linarith))
  refine (le_min Ap Am).trans ?_
  rw [← ENNReal.ofReal_min]
  refine ENNReal.ofReal_le_ofReal (hmin.trans (exp_le_exp.2 ?_))
  linarith

/-! ### `prop:far` without the affinity hypothesis -/

/-- Each `k ∈ K` labels exactly two coordinates of the two blocks (its `U_k` and `V_k`):
`∑ᵢ f(k₊ i) + ∑ⱼ f(k₋ j) = 2 ∑_{k ∈ K} f k`. -/
lemma sum_comp_labels {κ : Type*} [DecidableEq κ] (K : Finset κ) {mp mm : ℕ} (kp : Fin mp → κ) (km : Fin mm → κ)
    (hp : ∀ i, kp i ∈ K) (hm : ∀ j, km j ∈ K)
    (hcard : ∀ k ∈ K, (univ.filter fun i => kp i = k).card + (univ.filter fun j => km j = k).card = 2)
    (f : κ → ℝ) : ∑ i, f (kp i) + ∑ j, f (km j) = 2 * ∑ k ∈ K, f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := K) (g := kp) (fun i _ => hp i),
    ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := K) (g := km) (fun j _ => hm j), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e1 : ∑ i ∈ univ.filter (fun i => kp i = k), f (kp i) = (univ.filter fun i => kp i = k).card * f k := by
    rw [Finset.sum_congr rfl (g := fun _ => f k) (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ j ∈ univ.filter (fun j => km j = k), f (km j) = (univ.filter fun j => km j = k).card * f k := by
    rw [Finset.sum_congr rfl (g := fun _ => f k) (fun j hj => by rw [(Finset.mem_filter.1 hj).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2, ← add_mul]
  congr 1
  exact_mod_cast hcard k hk

/-- **Far-region bound** (`prop:far`, inequality `eq:far-main`) **without the affinity hypothesis.** Same setting as
`prop_far` ((FR1) brackets, (FR3) separation), with `Σ⁺_Q = Σ_sig,Q + Σ_n,Q` (signal plus noise), and, instead of
`hAff`, hypothesis (FR2) on the statistic: for each cube `Q`, the coordinates of `𝐗` split into the blocks `𝒦₊`
(`bp Q`, where `φ_{f⁺}(k) ≥ e⁻¹ φ_{f₀}(k)`) and `𝒦₋` (`bm Q`, where `φ_{f⁺}(k) ≤ e⁻¹ φ_{f₀}(k)`), each satisfying
(FR2); the coordinate labels `kp Q`, `km Q` take each `k ∈ K` exactly twice (`U_k` and `V_k`), and
`x_k(f⁺_Q) = log(d_g/d₀)` on `𝒦₊` (`xp Q`). Here `ε̄ = ε + ε' ≤ 1/20` and the constants are
`c_A = ½ min{1/18, ζ(½)}` (the paper's `½ min{½ c_ζ, ζ(½)}`, `c_ζ = 1/9`) and `C_A = 81/32` (the paper has `9/2`).
The affinity step (Markov, data processing under `Y ↦ 𝐗`, block affinities, `lem:nlaffinity`) is now proved. -/
theorem prop_far_of_blocks {Θ ι κ : Type*} [DecidableEq κ] (s : Finset ι) (hs : s.Nonempty) (Θfar : Set Θ)
    (cube : ι → Set Θ) (hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (Sig : Θ → Matrix (Fin n) (Fin n) ℝ) (Sm Ssig Sn : ι → Matrix (Fin n) (Fin n) ℝ)
    (hS₀ : S₀.PosDef) (hSig : ∀ θ, (Sig θ).PosDef) (hSm : ∀ Q, (Sm Q).PosDef) (hSp : ∀ Q, (Ssig Q + Sn Q).PosDef)
    (δ δ' ε ε' c₀ L t : ℝ) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20)
    (hbr1 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Sig θ - Sm Q).PosSemidef)
    (hbr2 : ∀ Q ∈ s, ∀ θ ∈ cube Q, (Ssig Q + Sn Q - Sig θ).PosSemidef)
    (hbrδ : ∀ Q ∈ s, (exp δ • Sm Q - (Ssig Q + Sn Q)).PosSemidef)
    (K : Finset κ) (xp xc : ι → κ → ℝ) (hδ' : ∀ Q ∈ s, ∀ k ∈ K, |xp Q k - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1)
    (bp bm : (Q : ι) → FarBlock S₀ (Ssig Q) (Sn Q) ε ε')
    (hplus : ∀ Q ∈ s, ∀ i, (bp Q).d₀ i ≤ exp 1 * (bp Q).dg i)
    (hminus : ∀ Q ∈ s, ∀ j, (bm Q).dg j ≤ exp (-1) * (bm Q).d₀ j)
    (kp : (Q : ι) → Fin (bp Q).m → κ) (km : (Q : ι) → Fin (bm Q).m → κ)
    (hkp : ∀ Q ∈ s, ∀ i, kp Q i ∈ K) (hkm : ∀ Q ∈ s, ∀ j, km Q j ∈ K)
    (hcard : ∀ Q ∈ s, ∀ k ∈ K,
      (univ.filter fun i => kp Q i = k).card + (univ.filter fun j => km Q j = k).card = 2)
    (hx : ∀ Q ∈ s, ∀ i, Real.log ((bp Q).dg i / (bp Q).d₀ i) = xp Q (kp Q i)) :
    volume.withDensity (fun x => ENNReal.ofReal (gaussDens S₀ x))
        {x | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens S₀ x) ≤
          ⨆ θ ∈ Θfar, ENNReal.ofReal (gaussDens (Sig θ) x)} ≤
      ENNReal.ofReal (s.card * exp (t / 2 + n * δ / 4 + (1 / 2) * min (1 / 18) (zeta (1 / 2)) * (2 * K.card) * δ'
        + (81 / 32) * (2 * K.card) * (ε + ε') ^ 2
        - (1 / 2) * min (1 / 18) (zeta (1 / 2)) * c₀ * (2 * K.card) / L ^ 2)) := by
  have hcA : (0 : ℝ) ≤ (1 / 2) * min (1 / 18) (zeta (1 / 2)) :=
    mul_nonneg (by norm_num) (le_min (by norm_num) (zeta_nonneg _))
  refine prop_far s hs Θfar cube hcover S₀ Sig Sm (fun Q => Ssig Q + Sn Q) hSig hSm hSp δ δ'
    ((1 / 2) * min (1 / 18) (zeta (1 / 2))) (81 / 32) (ε + ε') c₀ L t hcA hbr1 hbr2 hbrδ K xp xc hδ' hsep ?_
  intro Q hQ
  refine (affinity_le_nlaffinity hS₀ (hSp Q) h0 h0' hε (bp Q) (bm Q) (hplus Q hQ) (hminus Q hQ)
    (fun j => xp Q (km Q j))).trans (le_of_eq ?_)
  have hsum := sum_comp_labels K (kp Q) (km Q) (hkp Q hQ) (hkm Q hQ) (hcard Q hQ) (fun k => min (xp Q k ^ 2) 1)
  have hm := sum_comp_labels K (kp Q) (km Q) (hkp Q hQ) (hkm Q hQ) (hcard Q hQ) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hm
  simp only [hx Q hQ] at *
  congr 3
  rw [hsum, show ((bp Q).m : ℝ) + (bm Q).m = 2 * K.card by linarith]
  ring

end GaussianLean
