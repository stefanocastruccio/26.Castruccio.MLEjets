import GaussianLean.Tapers.QnormTaylor2
import MLEJets.GridTaper.Companion5bRegC2
/-!
# Companion Theorem 5(b): `lem:taper`(1) at second order (relative rate `|k|^{-2}`)

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `gridpilot`: `v^h_k = ‖χ̂‖² f_h(k){1 + O(|k|^{-2})}` from a
second-order relative Taylor bound of `f_h` on `B(k, |k|/2)`; the linear term cancels against the even `|χ̂|²`.)

* `TaylorAt`: relative second-order Taylor bound of `F` at `k` on `B(k,R)`.
* `taper_two_gen`: `|N_k - 2κF_h(k)| ≤ C(L₂ + 1/R² + h²)·2κF_h(k)` under `TaylorAt (F h) L₁ L₂ R k`, `L₁ ≤ 1`,
  uniformly over `GridHyp` (second-order form of `taper_one_lip_gen`).
-/

open MeasureTheory Filter
open scoped Real Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GaussianLean.TaperGrid
open Complex Set GaussianLean.Taper GaussianLean.Poisson

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Relative second-order Taylor bound of `F` at `k` on `B(k,R)`: a linear `ℓ` with `‖ℓ‖ ≤ L₁F(k)` and
`|F(k+ζ) - F(k) - ℓζ| ≤ L₂|ζ|²F(k)` for `|ζ| ≤ R`. -/
def TaylorAt (F : E → ℝ) (L₁ L₂ R : ℝ) (k : E) : Prop :=
  ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ L₁ * F k ∧ ∀ ζ : E, ‖ζ‖ ≤ R → |F (ζ + k) - F k - ℓ ζ| ≤ L₂ * ‖ζ‖ ^ 2 * F k

lemma one_add_rpow_neg_two_le {R : ℝ} (hR : 0 < R) : (1 + R) ^ (-(2 : ℝ)) ≤ 1 / R ^ 2 := by
  rw [Real.rpow_neg (by linarith), Real.rpow_two, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- `|χ̂|` is even. -/
lemma norm_chiHat_neg (χ : E → ℝ) (ζ : E) : ‖chiHat χ (-ζ)‖ = ‖chiHat χ ζ‖ := by
  unfold chiHat
  rw [neg_neg, ← norm_angFT_cplx_neg χ (-ζ), neg_neg]

set_option maxHeartbeats 1000000 in
/-- **`lem:taper`(1) at second order**: there is `C` (depending only on the class constants, `χ` and `δ`) with
`|N_k - 2κF_h(k)| ≤ C(L₂ + 1/R² + h²)·2κF_h(k)` whenever `F_h` has a relative second-order Taylor bound
(`L₁ ≤ 1`, `L₂`) on `B(k, R)`. -/
theorem taper_two_gen {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k ∈ Chd h δ, ∀ L₁ L₂ R : ℝ, 0 ≤ L₁ → L₁ ≤ 1 → 0 ≤ L₂ → 0 < R →
        TaylorAt (F h) L₁ L₂ R k →
        |Nk (F h) h χ k - twoKappa χ * F h k| ≤ C * (L₂ + 1 / R ^ 2 + h ^ 2) * (twoKappa χ * F h k) := by
  have hN0 : 0 < ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := integral_norm_sq_chiHat_pos hχ hne
  have hκ : twoKappa χ = ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := by rw [integral_norm_sq_chiHat hχ]; rfl
  set N0 := ∫ ζ, ‖chiHat χ ζ‖ ^ 2
  set W := ∫ ζ, (1 + ‖ζ‖) ^ (2 * β) * ‖chiHat χ ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  set W2 := ∫ ζ, (1 + ‖ζ‖) ^ (2 : ℝ) * ‖chiHat χ ζ‖ ^ 2
  have hW2 : 0 ≤ W2 := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (β + 2) (by linarith)
  obtain ⟨CT, hCT, htau⟩ := tauT_le hχ (2 * β) 2 zero_le_two
  obtain ⟨CT', hCT', htau'⟩ := tauT_le hχ (2 * β + 1) 2 zero_le_two
  set K := W2 + (Cf + 2) * CT' + (Cf * CT / (δ * π) ^ 2 + Cf * W + 2 * CE ^ 2 * CI / c0)
  have hK : 0 ≤ K := by positivity
  refine ⟨K / N0, by positivity, fun F hF h hh hh1 k hk L₁ L₂ R hL₁ hL₁1 hL₂ hR hTay => ?_⟩
  obtain ⟨ℓ, hℓ, hε⟩ := hTay
  rw [hκ]
  have hFh := hF.ratio h hh hh1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  -- (a) `‖q_k‖²` versus `N0 F(k)`
  have hA : |qnorm (F h) (chiHat χ) k - F h k * N0| ≤ F h k * (L₂ * W2 + (Cf + 2) * CT' / R ^ 2) := by
    have := qnorm_sub_le_taylor2 hFh (chiHat_rapid hχ) (chiHat_continuous hχ)
      (norm_chiHat_neg χ) k R L₁ L₂ hL₁ hL₂ ℓ hℓ hε
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hFk.le)
    have ht : tauT χ (2 * β + 1) R ≤ CT' / R ^ 2 :=
      (htau' R hR.le).trans (by
        calc CT' * (1 + R) ^ (-(2 : ℝ)) ≤ CT' * (1 / R ^ 2) :=
              mul_le_mul_of_nonneg_left (one_add_rpow_neg_two_le hR) hCT'
          _ = CT' / R ^ 2 := by ring)
    have ht' : (Cf + 1 + L₁) * tauT χ (2 * β + 1) R ≤ (Cf + 2) * (CT' / R ^ 2) :=
      mul_le_mul (by linarith) ht (tauT_nonneg _ _ _) (by linarith)
    have e : (Cf + 2) * (CT' / R ^ 2) = (Cf + 2) * CT' / R ^ 2 := by ring
    change L₂ * W2 + (Cf + 1 + L₁) * tauT χ (2 * β + 1) R ≤ _
    linarith
  -- (b) `∫_{C_h} F|q_k|²` versus `‖q_k‖²`
  obtain ⟨hB0, hB1⟩ := qnorm_sub_Ik hFh hχ hk
  have hB : qnorm (F h) (chiHat χ) k - Ik (F h) h χ k ≤ F h k * (h ^ 2 * (Cf * CT / (δ * π) ^ 2)) := by
    refine hB1.trans ?_
    have hR' : 0 < δ * π / h := by positivity
    have ht : tauT χ (2 * β) (δ * π / h) ≤ h ^ 2 * (CT / (δ * π) ^ 2) := by
      refine (htau _ hR'.le).trans ?_
      calc CT * (1 + δ * π / h) ^ (-(2 : ℝ)) ≤ CT * (1 / (δ * π / h) ^ 2) :=
            mul_le_mul_of_nonneg_left (one_add_rpow_neg_two_le hR') hCT
        _ = h ^ 2 * (CT / (δ * π) ^ 2) := by field_simp
    calc Cf * F h k * tauT χ (2 * β) (δ * π / h) ≤ Cf * F h k * (h ^ 2 * (CT / (δ * π) ^ 2)) := by gcongr
      _ = F h k * (h ^ 2 * (Cf * CT / (δ * π) ^ 2)) := by ring
  -- (c) `‖Φa^k‖²` versus `∫_{C_h} F|q_k|²`, with `ε = h²`
  have hE : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ CE * h ^ (β + 2) :=
    fun ω hω => halias h hh hh1 ω k hω hk
  have hh2 : 0 < h ^ 2 := by positivity
  have hC' := abs_Nk_sub_Ik hFh hχ hh k hE hh2
  have hQle := qnorm_le hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k
  have hIkle : Ik (F h) h χ k ≤ Cf * F h k * W := by linarith
  have hc2 : (1 + 1 / h ^ 2) * (CE * h ^ (β + 2)) ^ 2 * (∫ ω in Ch h, F h ω) ≤
      F h k * (h ^ 2 * (2 * CE ^ 2 * CI / c0)) := by
    have hpow : h ^ (β + 2) = h ^ β * h ^ 2 := by
      rw [Real.rpow_add hh, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hFk' : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hh1 k hkC
    have h2b : h ^ (2 * β) = (h ^ β) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; ring_nf
    have hhb : 0 ≤ h ^ β := Real.rpow_nonneg hh.le β
    have hIF := hF.intC h hh hh1
    have h1h : (1 + 1 / h ^ 2) * h ^ 2 ≤ 2 := by
      rw [add_mul, one_div, inv_mul_cancel₀ hh2.ne']; nlinarith
    calc (1 + 1 / h ^ 2) * (CE * h ^ (β + 2)) ^ 2 * (∫ ω in Ch h, F h ω)
        ≤ (1 + 1 / h ^ 2) * (CE * h ^ (β + 2)) ^ 2 * CI :=
          mul_le_mul_of_nonneg_left hIF (by positivity)
      _ = ((1 + 1 / h ^ 2) * h ^ 2) * (h ^ 2 * (h ^ β) ^ 2 * (CE ^ 2 * CI)) := by rw [hpow]; ring
      _ ≤ 2 * (h ^ 2 * (h ^ β) ^ 2 * (CE ^ 2 * CI)) := by gcongr
      _ = h ^ 2 * (2 * CE ^ 2 * CI / c0) * (c0 * h ^ (2 * β)) := by rw [h2b]; field_simp
      _ ≤ h ^ 2 * (2 * CE ^ 2 * CI / c0) * F h k := by gcongr
      _ = F h k * (h ^ 2 * (2 * CE ^ 2 * CI / c0)) := by ring
  have hCtot : |Nk (F h) h χ k - Ik (F h) h χ k| ≤
      F h k * (h ^ 2 * (Cf * W)) + F h k * (h ^ 2 * (2 * CE ^ 2 * CI / c0)) := by
    refine hC'.trans ?_
    have : h ^ 2 * Ik (F h) h χ k ≤ F h k * (h ^ 2 * (Cf * W)) := by
      calc h ^ 2 * Ik (F h) h χ k ≤ h ^ 2 * (Cf * F h k * W) := mul_le_mul_of_nonneg_left hIkle hh2.le
        _ = _ := by ring
    linarith
  set K3 := Cf * CT / (δ * π) ^ 2 + Cf * W + 2 * CE ^ 2 * CI / c0
  have hfin : |Nk (F h) h χ k - N0 * F h k| ≤ F h k * (L₂ * W2 + (Cf + 2) * CT' / R ^ 2 + h ^ 2 * K3) := by
    have e : Nk (F h) h χ k - N0 * F h k = (Nk (F h) h χ k - Ik (F h) h χ k) -
        (qnorm (F h) (chiHat χ) k - Ik (F h) h χ k) + (qnorm (F h) (chiHat χ) k - F h k * N0) := by ring
    rw [e]
    have h1 := abs_le.mp hCtot
    have h2 := abs_le.mp hA
    simp only [K3]
    rw [abs_le]; constructor <;> nlinarith
  refine hfin.trans ?_
  have hR2 : 0 < 1 / R ^ 2 := by positivity
  have hK3 : 0 ≤ K3 := by positivity
  have hX2 : 0 ≤ (Cf + 2) * CT' := by positivity
  have hK1 : W2 ≤ K := by simp only [K, K3] at *; linarith
  have hK2 : (Cf + 2) * CT' ≤ K := by simp only [K, K3] at *; linarith
  have hK3' : K3 ≤ K := by simp only [K, K3] at *; linarith
  have b1 : L₂ * W2 ≤ L₂ * K := mul_le_mul_of_nonneg_left hK1 hL₂
  have b2 : (Cf + 2) * CT' / R ^ 2 ≤ 1 / R ^ 2 * K := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hK2 hR2.le
  have b3 : h ^ 2 * K3 ≤ h ^ 2 * K := mul_le_mul_of_nonneg_left hK3' hh2.le
  calc F h k * (L₂ * W2 + (Cf + 2) * CT' / R ^ 2 + h ^ 2 * K3)
      ≤ F h k * ((L₂ + 1 / R ^ 2 + h ^ 2) * K) := by
        refine mul_le_mul_of_nonneg_left ?_ hFk.le; nlinarith
    _ = K / N0 * (L₂ + 1 / R ^ 2 + h ^ 2) * (N0 * F h k) := by field_simp

end GaussianLean.TaperGrid

namespace GaussianLean

open MeasureTheory

variable {d : ℕ}

/-- **Relative second-order Taylor bound of a folded density** (`lem:fold` for second differences): if
`c w_s ≤ G ≤ C w_s`, `s > d`, `‖DG(x)‖ ≤ A₁(1+|x|)^{-s-1}` and
`|G(x+z) - G(x) - DG(x)z| ≤ A₂|z|²(1+|x|)^{-s-2}` for `|z| ≤ ρ(1+|x|)` (on `|x| ≥ X₀`), then on the cell
`|y| ≤ π/h`, `|y| ≥ X₀`, the folded `G_h` has `ℓ = ∑_q DG(y + 2πq/h)` with `‖ℓ‖ ≤ (A₁K₁/c)(1+|y|)^{-1}G_h(y)` and
`|G_h(y+z) - G_h(y) - ℓz| ≤ (A₂K₂/c)(1+|y|)^{-2}|z|²G_h(y)` for `|z| ≤ ρ(1+|y|)`. -/
theorem foldSum_relTaylor {G : (Fin d → ℝ) → ℝ} {DG : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {c C A₁ A₂ s h ρ X₀ : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ G η) (hhi : ∀ η, G η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hh : 0 < h) (hh1 : h ≤ 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hD : ∀ x : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖DG x‖ ≤ A₁ * (1 + ‖x‖) ^ (-(s + 1)))
    (htay : ∀ x z : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖z‖ ≤ ρ * (1 + ‖x‖) →
      |G (x + z) - G x - DG x z| ≤ A₂ * ‖z‖ ^ 2 * (1 + ‖x‖) ^ (-(s + 2)))
    {y : Fin d → ℝ} (hy : ‖y‖ ≤ π / h) (hyX : X₀ ≤ ‖y‖) :
    ∃ ℓ : (Fin d → ℝ) →L[ℝ] ℝ,
      ‖ℓ‖ ≤ (A₁ * foldOneConst 1 (s + 1) d / c) / (1 + ‖y‖) * foldSum h G y ∧
      ∀ z : Fin d → ℝ, ‖z‖ ≤ ρ * (1 + ‖y‖) →
        |foldSum h G (z + y) - foldSum h G y - ℓ z| ≤
          (A₂ * foldOneConst 1 (s + 2) d / c) / (1 + ‖y‖) ^ 2 * ‖z‖ ^ 2 * foldSum h G y := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hG0 : ∀ η, 0 ≤ G η := fun η => le_trans (by positivity) (hlo η)
  set a := 2 * π / h
  set xq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => y + a • intVec q
  have hxq : ∀ q, X₀ ≤ ‖xq q‖ := fun q => hyX.trans (norm_le_norm_alias hh hy q)
  have hyq : ∀ q, ‖y‖ ≤ ‖xq q‖ := fun q => norm_le_norm_alias hh hy q
  set B1 : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-(s + 1))
  set B2 : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-(s + 2))
  have hs1 : (d : ℝ) < s + 1 := by linarith
  have hs2 : (d : ℝ) < s + 2 := by linarith
  have SB1 := summable_fold_of_le (C := 1) hh hs1 (g := B1) (fun η => by positivity) (fun η => by simp [B1]) y
  have SB2 := summable_fold_of_le (C := 1) hh hs2 (g := B2) (fun η => by positivity) (fun η => by simp [B2]) y
  have hDq : ∀ q, ‖DG (xq q)‖ ≤ A₁ * B1 (xq q) := fun q => hD _ (hxq q)
  have hSD : Summable fun q => DG (xq q) :=
    Summable.of_norm_bounded (SB1.mul_left A₁) hDq
  refine ⟨∑' q, DG (xq q), ?_, ?_⟩
  · have hK := (fold_one (f := B1) (c := 1) (C := 1) one_pos (fun η => by simp [B1]) (fun η => le_of_eq (by simp [B1])) hs1 hh hh1 y).2
    have hF := (fold_one hc hlo hhi hs hh hh1 y).1
    rw [mEnv_eq_wEnv hh hy] at hK hF
    simp only [wEnv] at hK hF
    have hy1 : 0 < 1 + ‖y‖ := by positivity
    have hpow : (1 + ‖y‖) ^ (-(s + 1)) = (1 + ‖y‖) ^ (-s) / (1 + ‖y‖) := by
      rw [show -(s + 1) = -s - 1 by ring, Real.rpow_sub_one hy1.ne']
    have hn : ‖∑' q, DG (xq q)‖ ≤ ∑' q, A₁ * B1 (xq q) :=
      tsum_of_norm_bounded (SB1.mul_left A₁).hasSum hDq
    calc ‖∑' q, DG (xq q)‖ ≤ ∑' q, A₁ * B1 (xq q) := hn
      _ = A₁ * foldSum h B1 y := by rw [tsum_mul_left]; rfl
      _ ≤ A₁ * (foldOneConst 1 (s + 1) d * (1 + ‖y‖) ^ (-(s + 1))) :=
          mul_le_mul_of_nonneg_left hK hA₁
      _ = (A₁ * foldOneConst 1 (s + 1) d / c) / (1 + ‖y‖) * (c * (1 + ‖y‖) ^ (-s)) := by
          rw [hpow]; field_simp
      _ ≤ _ := by
          have hK0 : 0 ≤ foldOneConst 1 (s + 1) d := foldOneConst_nonneg zero_le_one
          exact mul_le_mul_of_nonneg_left hF (by positivity)
  · intro z hz
    have S1 := summable_fold_of_le hh hs hG0 hhi (z + y)
    have S0 := summable_fold_of_le hh hs hG0 hhi y
    have hρ : 0 ≤ ρ := by
      by_contra hn; push Not at hn
      have : ρ * (1 + ‖y‖) < 0 := mul_neg_of_neg_of_pos hn (by positivity)
      linarith [norm_nonneg z]
    have hterm : ∀ q : Fin d → ℤ, |G ((z + y) + a • intVec q) - G (y + a • intVec q) - DG (xq q) z| ≤
        A₂ * ‖z‖ ^ 2 * B2 (xq q) := by
      intro q
      have e : (z + y) + a • intVec q = xq q + z := by simp only [xq]; abel
      rw [e]
      apply htay _ _ (hxq q)
      calc ‖z‖ ≤ ρ * (1 + ‖y‖) := hz
        _ ≤ ρ * (1 + ‖xq q‖) := by gcongr; exact hyq q
    have hSl : Summable fun q => DG (xq q) z :=
      (ContinuousLinearMap.apply ℝ ℝ z).summable hSD
    have hℓ : (∑' q, DG (xq q)) z = ∑' q, DG (xq q) z :=
      (ContinuousLinearMap.apply ℝ ℝ z).map_tsum hSD
    have hSd : Summable fun q : Fin d → ℤ =>
        |G ((z + y) + a • intVec q) - G (y + a • intVec q) - DG (xq q) z| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (SB2.mul_left (A₂ * ‖z‖ ^ 2))
    have hdiff : foldSum h G (z + y) - foldSum h G y - (∑' q, DG (xq q)) z =
        ∑' q, (G ((z + y) + a • intVec q) - G (y + a • intVec q) - DG (xq q) z) := by
      rw [hℓ]; unfold foldSum; rw [← (S1.tsum_sub S0), ← ((S1.sub S0).tsum_sub hSl)]
    have hK := (fold_one (f := B2) (c := 1) (C := 1) one_pos (fun η => by simp [B2]) (fun η => le_of_eq (by simp [B2])) hs2 hh hh1 y).2
    have hF := (fold_one hc hlo hhi hs hh hh1 y).1
    rw [mEnv_eq_wEnv hh hy] at hK hF
    simp only [wEnv] at hK hF
    have hy1 : 0 < 1 + ‖y‖ := by positivity
    have hpow : (1 + ‖y‖) ^ (-(s + 2)) = (1 + ‖y‖) ^ (-s) / (1 + ‖y‖) ^ 2 := by
      rw [show -(s + 2) = -s - 2 by ring, Real.rpow_sub hy1, Real.rpow_two]
    rw [hdiff]
    calc |∑' q, (G ((z + y) + a • intVec q) - G (y + a • intVec q) - DG (xq q) z)|
        ≤ ∑' q, |G ((z + y) + a • intVec q) - G (y + a • intVec q) - DG (xq q) z| := by
          have := norm_tsum_le_tsum_norm
            (f := fun q => G ((z + y) + a • intVec q) - G (y + a • intVec q) - DG (xq q) z)
            (by simpa only [Real.norm_eq_abs] using hSd)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' q, A₂ * ‖z‖ ^ 2 * B2 (xq q) := hSd.tsum_le_tsum hterm (SB2.mul_left _)
      _ = A₂ * ‖z‖ ^ 2 * foldSum h B2 y := by rw [tsum_mul_left]; rfl
      _ ≤ A₂ * ‖z‖ ^ 2 * (foldOneConst 1 (s + 2) d * (1 + ‖y‖) ^ (-(s + 2))) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (A₂ * foldOneConst 1 (s + 2) d / c) / (1 + ‖y‖) ^ 2 * ‖z‖ ^ 2 * (c * (1 + ‖y‖) ^ (-s)) := by
          rw [hpow]; field_simp
      _ ≤ _ := by
          have hK0 : 0 ≤ foldOneConst 1 (s + 2) d := foldOneConst_nonneg zero_le_one
          exact mul_le_mul_of_nonneg_left hF (by positivity)

end GaussianLean

namespace Microergodic.GridModelPaper

open GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson CompanionLoc Metric

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

set_option maxHeartbeats 2000000 in
/-- **The smoothing lemma on the grid at second order** (positive symbol): for an even measurable `g` with
`c₁(1+|ω|)^{-s} ≤ g ≤ c₂(1+|ω|)^{-s}`, `s > d`, a derivative `Dg` with `‖Dg(ω)‖ ≤ A₁(1+|ω|)^{-s-1}` and the
second-order Taylor bound `|g(ω+ζ) - g(ω) - Dg(ω)ζ| ≤ A₂|ζ|²(1+|ω|)^{-s-2}` for `|ζ| ≤ (1+|ω|)/2` (both on
`|ω| ≥ X₀`), `|B^h_g(k) - (2π)^d‖χ‖² g_h(k)| ≤ C|k|^{-s-2}` for `h_N ≤ 1`, `k ∈ 𝒦_N`, `|k| ≥ X`. -/
theorem gridB_smooth_rate2 {g : Freq d → ℝ} {s c₁ c₂ A₁ A₂ X₀ : ℝ} (hs : (d : ℝ) < s) (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) (hc₁ : 0 < c₁) (hlo : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-s) ≤ g ω)
    (hhi : ∀ ω, g ω ≤ c₂ * (1 + ‖ω‖) ^ (-s)) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (Dg : Freq d → Freq d →L[ℝ] ℝ)
    (hD : ∀ ω : Freq d, X₀ ≤ ‖ω‖ → ‖Dg ω‖ ≤ A₁ * (1 + ‖ω‖) ^ (-(s + 1)))
    (hT : ∀ ω ζ : Freq d, X₀ ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |g (ω + ζ) - g ω - Dg ω ζ| ≤ A₂ * ‖ζ‖ ^ 2 * (1 + ‖ω‖) ^ (-(s + 2))) :
    ∃ C X, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, X ≤ ‖freqPt D.L k‖ →
      |gridB g D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (gE g) (freqPt D.L k)| ≤ C * ‖freqPt D.L k‖ ^ (-(s + 2)) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc₂ : 0 ≤ c₂ := by
    have := (hlo 0).trans (hhi 0); simp at this; linarith
  set G := gE g with hGdef
  have hG : ∀ y, G y = g (WithLp.toLp 2 y) := gE_of_even hge
  set c' := c₁ * (1 + (d : ℝ)) ^ (-s)
  have hc' : 0 < c' := by positivity
  have hGlo : ∀ y, c' * (1 + ‖y‖) ^ (-s) ≤ G y := by
    intro y
    rw [hG]
    refine le_trans ?_ (hlo _)
    have h1 : 1 + ‖(WithLp.toLp 2 y : Freq d)‖ ≤ (1 + d) * (1 + ‖y‖) := by
      have := norm_toLp_le y; nlinarith [norm_nonneg y]
    have h2 : ((1 + d) * (1 + ‖y‖)) ^ (-s) ≤ (1 + ‖(WithLp.toLp 2 y : Freq d)‖) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h2
    simp only [c']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hc₁.le
  have hGhi : ∀ y, G y ≤ c₂ * (1 + ‖y‖) ^ (-s) := by
    intro y
    rw [hG]
    refine (hhi _).trans (mul_le_mul_of_nonneg_left ?_ hc₂)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toLp (ι := Fin d) y]) (by linarith)
  have hGm : Measurable G := by
    have e : G = fun y => g (WithLp.toLp 2 y) := funext hG
    rw [e]; exact hgm.comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hGe : ∀ y, G (-y) = G y := fun y => by rw [hG, hG, WithLp.toLp_neg, hge]
  have hFG := gridHyp_foldE hc' hGlo hGhi hs hGm
  -- the derivative and Taylor bounds in sup-norm coordinates
  set T : (Fin d → ℝ) →L[ℝ] Freq d := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hTa : ∀ y, T y = WithLp.toLp 2 y := fun y => rfl
  have hTn : ‖T‖ ≤ 1 + d :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by rw [hTa]; exact norm_toLp_le y
  set DG : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun x => (Dg (WithLp.toLp 2 x)).comp T
  set ρ : ℝ := 1 / (2 * (1 + d))
  have hρ : 0 < ρ := by positivity
  set A₁' := A₁ * (1 + d)
  set A₂' := A₂ * (1 + d) ^ 2
  have hDG : ∀ x : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖DG x‖ ≤ A₁' * (1 + ‖x‖) ^ (-(s + 1)) := by
    intro x hx
    have hx' : X₀ ≤ ‖(WithLp.toLp 2 x : Freq d)‖ := hx.trans (norm_le_norm_toLp (ι := Fin d) x)
    have hb : (1 + ‖(WithLp.toLp 2 x : Freq d)‖) ^ (-(s + 1)) ≤ (1 + ‖x‖) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toLp (ι := Fin d) x]) (by linarith)
    calc ‖DG x‖ ≤ ‖Dg (WithLp.toLp 2 x)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (A₁ * (1 + ‖x‖) ^ (-(s + 1))) * (1 + d) := by
          refine mul_le_mul ((hD _ hx').trans (mul_le_mul_of_nonneg_left hb hA₁)) hTn (norm_nonneg _)
            (by positivity)
      _ = A₁' * (1 + ‖x‖) ^ (-(s + 1)) := by simp only [A₁']; ring
  have hTG : ∀ x z : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖z‖ ≤ ρ * (1 + ‖x‖) →
      |G (x + z) - G x - DG x z| ≤ A₂' * ‖z‖ ^ 2 * (1 + ‖x‖) ^ (-(s + 2)) := by
    intro x z hx hz
    have hx' : X₀ ≤ ‖(WithLp.toLp 2 x : Freq d)‖ := hx.trans (norm_le_norm_toLp (ι := Fin d) x)
    have hzx : ‖(WithLp.toLp 2 z : Freq d)‖ ≤ (1 + ‖(WithLp.toLp 2 x : Freq d)‖) / 2 := by
      have h1 := norm_toLp_le z
      have h2 := norm_le_norm_toLp (ι := Fin d) x
      have h3 : (1 + d) * ‖z‖ ≤ (1 + ‖x‖) / 2 := by
        have := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 1 + d)
        calc (1 + d) * ‖z‖ ≤ (1 + d) * (ρ * (1 + ‖x‖)) := this
          _ = (1 + ‖x‖) / 2 := by simp only [ρ]; field_simp
      linarith
    have hb : (1 + ‖(WithLp.toLp 2 x : Freq d)‖) ^ (-(s + 2)) ≤ (1 + ‖x‖) ^ (-(s + 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toLp (ι := Fin d) x]) (by linarith)
    have := hT _ _ hx' hzx
    rw [hG, hG, WithLp.toLp_add]
    simp only [DG, ContinuousLinearMap.comp_apply, hTa]
    refine this.trans ?_
    have hz2 : ‖(WithLp.toLp 2 z : Freq d)‖ ^ 2 ≤ (1 + d) ^ 2 * ‖z‖ ^ 2 := by
      have := norm_toLp_le z
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
    calc A₂ * ‖(WithLp.toLp 2 z : Freq d)‖ ^ 2 * (1 + ‖(WithLp.toLp 2 x : Freq d)‖) ^ (-(s + 2))
        ≤ A₂ * ((1 + d) ^ 2 * ‖z‖ ^ 2) * (1 + ‖x‖) ^ (-(s + 2)) := by gcongr
      _ = A₂' * ‖z‖ ^ 2 * (1 + ‖x‖) ^ (-(s + 2)) := by simp only [A₂']; ring
  -- the taper constant
  have hδ : (0 : ℝ) < 1 - D.c := by linarith
  have hδ1 : 1 - D.c ≤ 1 := by linarith
  have hc₂p : 0 < c₂ := by
    have := (hlo 0).trans (hhi 0); simp at this; linarith
  obtain ⟨CP, hCP, HP⟩ := taper_two_gen (β := s / 2) (c0 := c' * (1 + π) ^ (-s))
    (CI := foldOneConst c₂ s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s)) (by positivity)
    (div_pos (foldOneConst_pos M (s := s) hc₂p) hc') (by positivity)
    (mul_nonneg (foldOneConst_pos M (s := s) hc₂p).le (integral_nonneg fun x => by positivity))
    M.isTaper (GridModelPaper.chi_ne M) hδ hδ1
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2) with hcχ
  have hcχ0 : 0 ≤ cχ := by positivity
  set K1 := foldOneConst 1 (s + 1) d
  set K2 := foldOneConst 1 (s + 2) d
  set Kc := foldOneConst c₂ s d
  have hK1 : 0 ≤ K1 := foldOneConst_nonneg zero_le_one
  have hK2 : 0 ≤ K2 := foldOneConst_nonneg zero_le_one
  have hKc : 0 ≤ Kc := foldOneConst_nonneg hc₂
  have hA₁' : 0 ≤ A₁' := by positivity
  have hA₂' : 0 ≤ A₂' := by positivity
  set Y := A₂' * K2 / c' * (1 + d) ^ 2 + ((1 + d) / ρ) ^ 2 + (D.c * π) ^ 2
  have hY : 0 ≤ Y := by positivity
  refine ⟨CP * Y * cχ * Kc * (1 + d) ^ s, (1 + d) * (max X₀ (A₁' * K1 / c') + 1),
    fun N hh1 k hk hkX => ?_⟩
  have hh := M.design.h_pos N
  have hkC := M.mem_Chd hk
  have hk0 := M.norm_freq_pos hk
  have hkle := M.norm_freq_le hk
  set kk := freqPt D.L k
  set y := WithLp.ofLp kk
  have hyk : ‖y‖ ≤ π / D.h N := by
    have h1 : ‖y‖ ≤ ‖kk‖ := by simpa using MLEJets.PcLower.norm_ofLp_le kk
    have h3 : D.c * π / D.h N ≤ π / D.h N := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hh.le
    linarith
  have hky : ‖kk‖ ≤ (1 + d) * ‖y‖ := by
    have := norm_toLp_le y; simpa [y] using this
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have hyM : max X₀ (A₁' * K1 / c') + 1 ≤ ‖y‖ := by
    by_contra hn; push Not at hn
    have : (1 + d) * ‖y‖ < (1 + d) * (max X₀ (A₁' * K1 / c') + 1) := mul_lt_mul_of_pos_left hn (by positivity)
    linarith
  have hyX : X₀ ≤ ‖y‖ := by linarith [le_max_left X₀ (A₁' * K1 / c')]
  have hyA : A₁' * K1 / c' ≤ 1 + ‖y‖ := by linarith [le_max_right X₀ (A₁' * K1 / c')]
  set R := ρ * ‖kk‖ / (1 + d)
  have hR : 0 < R := by positivity
  have hRy : ∀ ζ : Freq d, ‖ζ‖ ≤ R → ‖WithLp.ofLp ζ‖ ≤ ρ * (1 + ‖y‖) := by
    intro ζ hζ
    have h1 : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖ := by simpa using MLEJets.PcLower.norm_ofLp_le ζ
    have h2 : R ≤ ρ * (1 + ‖y‖) := by
      simp only [R]; rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨ℓ, hℓ, hℓT⟩ := foldSum_relTaylor hc' hGlo hGhi hs hh hh1 hA₁' hA₂' hDG hTG hyk hyX
  set L₁ := (A₁' * K1 / c') / (1 + ‖y‖)
  set L₂ := (A₂' * K2 / c') / (1 + ‖y‖) ^ 2
  have hL₁ : 0 ≤ L₁ := by positivity
  have hL₁1 : L₁ ≤ 1 := by simp only [L₁]; rw [div_le_one hy1]; exact hyA
  have hL₂ : 0 ≤ L₂ := by positivity
  have hTay : TaylorAt (foldE (D.h N) G) L₁ L₂ R kk := by
    refine ⟨ℓ.comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap, ?_, fun ζ hζ => ?_⟩
    · have hE1 : ‖((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap :
          Freq d →L[ℝ] (Fin d → ℝ))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => by
          rw [one_mul]; exact MLEJets.PcLower.norm_ofLp_le ζ
      calc ‖ℓ.comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap‖
          ≤ ‖ℓ‖ * ‖((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap :
            Freq d →L[ℝ] (Fin d → ℝ))‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖ℓ‖ * 1 := mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)
        _ = ‖ℓ‖ := mul_one _
        _ ≤ L₁ * foldSum (D.h N) G y := hℓ
    · have h1 := hℓT (WithLp.ofLp ζ) (hRy ζ hζ)
      have hz : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖ := by simpa using MLEJets.PcLower.norm_ofLp_le ζ
      have hF0 : 0 ≤ foldSum (D.h N) G y :=
        le_trans (mul_nonneg hc'.le (mEnv_nonneg _ _ _)) (fold_one hc' hGlo hGhi hs hh hh1 y).1
      simp only [foldE, WithLp.ofLp_add, ContinuousLinearMap.comp_apply]
      refine h1.trans ?_
      have hz2 : ‖WithLp.ofLp ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      calc L₂ * ‖WithLp.ofLp ζ‖ ^ 2 * foldSum (D.h N) G y ≤ L₂ * ‖ζ‖ ^ 2 * foldSum (D.h N) G y := by gcongr
        _ = _ := rfl
  have A1 := HP (fun h => foldE h G) hFG (D.h N) hh hh1 kk hkC L₁ L₂ R hL₁ hL₁1 hL₂ hR hTay
  simp only [twoKappa] at A1
  rw [← hcχ] at A1
  -- the rate factor
  have hfac : L₂ + 1 / R ^ 2 + D.h N ^ 2 ≤ Y / ‖kk‖ ^ 2 := by
    have t1 : L₂ ≤ A₂' * K2 / c' * (1 + d) ^ 2 / ‖kk‖ ^ 2 := by
      simp only [L₂]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ‖kk‖ ^ 2 ≤ (1 + d) ^ 2 * (1 + ‖y‖) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hk0.le (by nlinarith) 2
      have h0 : 0 ≤ A₂' * K2 / c' := by positivity
      nlinarith
    have t2 : 1 / R ^ 2 = ((1 + d) / ρ) ^ 2 / ‖kk‖ ^ 2 := by
      simp only [R]; field_simp
    have t3 : D.h N ^ 2 ≤ (D.c * π) ^ 2 / ‖kk‖ ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [le_div_iff₀ hh] at hkle; linarith
    calc L₂ + 1 / R ^ 2 + D.h N ^ 2 ≤ A₂' * K2 / c' * (1 + d) ^ 2 / ‖kk‖ ^ 2 +
          ((1 + d) / ρ) ^ 2 / ‖kk‖ ^ 2 + (D.c * π) ^ 2 / ‖kk‖ ^ 2 := by rw [t2]; linarith
      _ = Y / ‖kk‖ ^ 2 := by simp only [Y]; field_simp
  have hgi : Integrable g := by
    refine ((integrable_bracket hs).const_mul c₂).mono' hgm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) (hlo ω))]; exact hhi ω
  have hfd : FoldDens (D.h N) G := MLEJets.FarGrid.foldDens_of_bounds hc' hGlo hGhi hs hGm hGe hh hh1
  have eG := gridB_eq_Nk hgi hh (M.design.pts_inj N) (M.chi_off N) hfd kk
  rw [eG]
  have hm : mEnv (D.h N) s y = (1 + ‖y‖) ^ (-s) := mEnv_eq_wEnv hh hyk
  have hmk : (1 + ‖y‖) ^ (-s) ≤ (1 + d) ^ s * ‖kk‖ ^ (-s) := by
    have := wE_le s hs0.le kk
    refine this.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith)) (by positivity))
  have FP := (fold_one hc' hGlo hGhi hs hh hh1 y).2
  rw [hm] at FP
  have FP0 : 0 ≤ foldE (D.h N) G kk :=
    le_trans (mul_nonneg hc'.le (mEnv_nonneg _ _ _)) (fold_one hc' hGlo hGhi hs hh hh1 y).1
  set Fk := foldE (D.h N) G kk
  have FP' : Fk ≤ Kc * ((1 + d) ^ s * ‖kk‖ ^ (-s)) :=
    (show Fk ≤ Kc * (1 + ‖y‖) ^ (-s) from FP).trans (mul_le_mul_of_nonneg_left hmk hKc)
  have hkk : ‖kk‖ ^ (-s) / ‖kk‖ ^ 2 = ‖kk‖ ^ (-(s + 2)) := by
    rw [show -(s + 2) = -s - 2 by ring, Real.rpow_sub hk0, Real.rpow_two]
  calc |Nk (foldE (D.h N) G) (D.h N) D.χ kk - cχ * Fk| ≤ CP * (L₂ + 1 / R ^ 2 + D.h N ^ 2) * (cχ * Fk) := A1
    _ ≤ CP * (Y / ‖kk‖ ^ 2) * (cχ * (Kc * ((1 + d) ^ s * ‖kk‖ ^ (-s)))) := by gcongr
    _ = CP * Y * cχ * Kc * (1 + d) ^ s * (‖kk‖ ^ (-s) / ‖kk‖ ^ 2) := by ring
    _ = _ := by rw [hkk]


end Microergodic.GridModelPaper
