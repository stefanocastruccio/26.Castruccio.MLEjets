import MLEJets.FarDensity
import GaussianLean.Densities.ContrastAffinity

/-!
# `lem:far-contrast`: the affinity of contrasts

Contrasts `Z = CY ∈ ℝ^{n'}` (`C = Aᵀ`, `n'` independent rows, `r₀ = n - n'`; `AᵀM = 0` is not needed, only the rank of
`A`). For a block statistic `𝐗 = WY` (independent rows, pencil `(WΣ₀Wᵀ, WΣ₁Wᵀ)` with eigenvalues `μ`):

* `contrast_affinity_le` (library `GaussianLean/Densities/ContrastAffinity.lean`; the data-processing step for contrasts): project the rows of `W` onto `range Cᵀ`
  (`P = CᵀGC`, `G = (CCᵀ)⁻¹`): `𝐗̃ = WPY = B Z`, `B = WCᵀG`, a statistic of the contrasts; the covariances of `𝐗̃` and
  `𝐗` differ by rank `≤ 2 rank(1 - P) ≤ 2r₀` (`rank_proj_cov_sub_le`); keep `rank B ≥ m - r₀` independent rows of `B`
  (`exists_sel_vecMul_injective`) and the same coordinates of `𝐗`; then `far_contrast_step` and the affinity bound for
  a statistic (`lintegral_sqrt_gaussDens_le`, `affinityDet_le_exp_Phi`) give
  `𝒜(N(0,CΣ₀Cᵀ), N(0,CΣ₁Cᵀ)) ≤ exp{-(½∑min{ζ(log μᵢ),1} - 5r₀)}`;
* `affinity_contrast_le_nlaffinity`: `lem:nlaffinity` for contrasts, with the extra `5r₀`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Matrix Real Finset GaussianLean.Density
open scoped ENNReal

variable {n n' : ℕ}

/-- **`lem:nlaffinity` for contrasts.** Setting of `affinity_le_nlaffinity`, for the contrasts `Z = CY`
(`n'` independent rows, `r₀ = n - n'`): the Hellinger affinity of `N(0,CΣ₀Cᵀ)` and `N(0,CΣ⁺Cᵀ)` is at most
`exp{-(c(∑min{aᵢ²,1} + ∑min{bⱼ²,1}) - (81/32)(m₊+m₋)ε̄² - 5r₀)}`. -/
theorem affinity_contrast_le_nlaffinity {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} {ε ε' : ℝ} (hS₀ : S₀.PosDef)
    (hSp : (Ssig + Sn).PosDef) (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20)
    (C : Matrix (Fin n') (Fin n) ℝ) (hC : Function.Injective C.vecMul)
    (bp bm : FarBlock S₀ Ssig Sn ε ε') (hplus : ∀ i, bp.d₀ i ≤ exp 1 * bp.dg i)
    (hminus : ∀ j, bm.dg j ≤ exp (-1) * bm.d₀ j) (b : Fin bm.m → ℝ) :
    ∫⁻ z, (ENNReal.ofReal (gaussDens (C * S₀ * Cᵀ) z) *
        ENNReal.ofReal (gaussDens (C * (Ssig + Sn) * Cᵀ) z)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-((1 / 4) * min (1 / 18) (zeta (1 / 2)) *
        (∑ i, min (Real.log (bp.dg i / bp.d₀ i) ^ 2) 1 + ∑ j, min (b j ^ 2) 1) -
        (81 / 32) * (bp.m + bm.m) * (ε + ε') ^ 2 - 5 * ((n - n' : ℕ) : ℝ)))) := by
  obtain ⟨Bp, hBp, hp0, mup, hmup, hpg⟩ := bp.exists_diag hS₀ hSp
  obtain ⟨Bm, hBm, hm0, mum, hmum, hmg⟩ := bm.exists_diag hS₀ hSp
  set Φp := (1 / 2) * ∑ i, min (zeta (Real.log (mup i))) 1
  set Φm := (1 / 2) * ∑ i, min (zeta (Real.log (mum i))) 1
  set r : ℝ := ((n - n' : ℕ) : ℝ)
  have hApos : ∀ (bb : FarBlock S₀ Ssig Sn ε ε'), (bb.W * (Ssig + Sn) * bb.Wᵀ) =
      bb.W * Ssig * bb.Wᵀ + bb.W * Sn * bb.Wᵀ := fun bb => by rw [Matrix.mul_add, Matrix.add_mul]
  have Ap := contrast_affinity_le hS₀ hSp C hC bp.W bp.hW Bp hBp mup hp0 (by rw [hApos]; exact hpg)
  have Am := contrast_affinity_le hS₀ hSp C hC bm.W bm.hW Bm hBm mum hm0 (by rw [hApos]; exact hmg)
  have hp := nlaffinity_plus _ _ _ Bp hBp mup bp.d₀ bp.dg ε ε' h0 h0' (by linarith) bp.hd₀ bp.hdg hplus hmup hp0
    hpg bp.hA₀u bp.hA₀l bp.hsu bp.hsl bp.hn0 bp.hn
  have hm := (nlaffinity_minus _ _ _ Bm hBm mum bm.d₀ bm.dg ε ε' h0 h0' hε bm.hd₀ hminus hmum hm0 hmg bm.hA₀l
    bm.hsu bm.hn).2
  have hc := nlaffinity Φp Φm (ε + ε') (fun i => Real.log (bp.dg i / bp.d₀ i)) b hp hm
  have hmin : min (exp (-(Φp - 5 * r))) (exp (-(Φm - 5 * r))) ≤ exp (-((1 / 2) * (Φp + Φm) - 5 * r)) := by
    rcases le_total Φp Φm with h | h
    · exact (min_le_right _ _).trans (exp_le_exp.2 (by linarith))
    · exact (min_le_left _ _).trans (exp_le_exp.2 (by linarith))
  refine (le_min Ap Am).trans ?_
  rw [← ENNReal.ofReal_min]
  refine ENNReal.ofReal_le_ofReal (hmin.trans (exp_le_exp.2 ?_))
  linarith

/-- **`lem:far-contrast`** (`eq:far-main` for the REML likelihood of the contrasts, with the extra factor `e^{5r₀}`).
Setting and hypotheses of `prop_far_of_blocks` (`prop:far`: (FR1) brackets, (FR2) on the blocks of the statistic `𝐗`,
(FR3) separation) for `Y ~ N(0,Σ)` on `ℝⁿ`; the contrasts are `Z = CY ∈ ℝ^{n'}` for any `C` with `n'` independent rows
(the paper's `Aᵀ`, `AᵀM = 0`, `rank A = n - r₀`), `r₀ = n - n'`, with laws `N(0, CΣCᵀ)`. Then the probability under the
truth that `sup_{θ far} φ̃_θ(Z) ≥ e^{-t}φ̃₀(Z)` is at most the bound of `prop_far_of_blocks` in dimension `n'`
times `e^{5r₀}`. -/
theorem lem_far_contrast {Θ ι κ : Type*} [DecidableEq κ] (s : Finset ι) (hs : s.Nonempty) (Θfar : Set Θ)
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
    (hx : ∀ Q ∈ s, ∀ i, Real.log ((bp Q).dg i / (bp Q).d₀ i) = xp Q (kp Q i))
    (C : Matrix (Fin n') (Fin n) ℝ) (hC : Function.Injective C.vecMul) :
    volume.withDensity (fun z => ENNReal.ofReal (gaussDens (C * S₀ * Cᵀ) z))
        {z | ENNReal.ofReal (exp (-t)) * ENNReal.ofReal (gaussDens (C * S₀ * Cᵀ) z) ≤
          ⨆ θ ∈ Θfar, ENNReal.ofReal (gaussDens (C * Sig θ * Cᵀ) z)} ≤
      ENNReal.ofReal (s.card * exp (t / 2 + n' * δ / 4 + (1 / 2) * min (1 / 18) (zeta (1 / 2)) * (2 * K.card) * δ'
        + (81 / 32) * (2 * K.card) * (ε + ε') ^ 2
        - (1 / 2) * min (1 / 18) (zeta (1 / 2)) * c₀ * (2 * K.card) / L ^ 2 + 5 * ((n - n' : ℕ) : ℝ))) := by
  have hcA : (0 : ℝ) ≤ (1 / 2) * min (1 / 18) (zeta (1 / 2)) :=
    mul_nonneg (by norm_num) (le_min (by norm_num) (zeta_nonneg _))
  refine prop_far_slack s hs Θfar cube hcover (C * S₀ * Cᵀ) (fun θ => C * Sig θ * Cᵀ) (fun Q => C * Sm Q * Cᵀ)
    (fun Q => C * (Ssig Q + Sn Q) * Cᵀ) (fun θ => posDef_mul_mul_transpose (hSig θ) hC)
    (fun Q => posDef_mul_mul_transpose (hSm Q) hC) (fun Q => posDef_mul_mul_transpose (hSp Q) hC) δ δ'
    ((1 / 2) * min (1 / 18) (zeta (1 / 2))) (81 / 32) (ε + ε') c₀ L t (5 * ((n - n' : ℕ) : ℝ)) hcA
    (fun Q hQ θ hθ => by
      have := posSemidef_mul_mul_transpose (hbr1 Q hQ θ hθ) C
      rwa [Matrix.mul_sub, Matrix.sub_mul] at this)
    (fun Q hQ θ hθ => by
      have := posSemidef_mul_mul_transpose (hbr2 Q hQ θ hθ) C
      rwa [Matrix.mul_sub, Matrix.sub_mul] at this)
    (fun Q hQ => by
      have := posSemidef_mul_mul_transpose (hbrδ Q hQ) C
      rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at this)
    K xp xc hδ' hsep ?_
  intro Q hQ
  refine (affinity_contrast_le_nlaffinity hS₀ (hSp Q) h0 h0' hε C hC (bp Q) (bm Q) (hplus Q hQ) (hminus Q hQ)
    (fun j => xp Q (km Q j))).trans (le_of_eq ?_)
  have hsum := sum_comp_labels K (kp Q) (km Q) (hkp Q hQ) (hkm Q hQ) (hcard Q hQ) (fun k => min (xp Q k ^ 2) 1)
  have hm := sum_comp_labels K (kp Q) (km Q) (hkp Q hQ) (hkm Q hQ) (hcard Q hQ) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hm
  simp only [hx Q hQ] at *
  congr 3
  rw [hsum, show ((bp Q).m : ℝ) + (bm Q).m = 2 * K.card by linarith]
  ring

end GaussianLean
