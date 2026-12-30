import MLEJets.Partials19a
import MLEJets.GridTaper.Companion5bStatement
import MLEJets.GridTaper.CompanionSmoothJ
/-!
# Companion Theorem 5(b): the quantitative smoothing lemma (shared input of Lemmas `gridlambda` and `gridpilot`)

(companion paper: `supplement_aos_flat.tex`, Section `app:gridbeta`: "by the smoothing lemma with rate, `B^h_g(k) =
‖χ̂‖² g_h(k){1 + O(|k|^{-1})}`"; the rate comes from a relative gradient bound `|∇ log g_h| ≤ C|k|^{-1}` on
`B(k, |k|/2)`.)

* `taper_one_lip_gen`: `lem:taper`(1) with an explicit rate for a general relative Lipschitz constant `L` and radius
  `R`: `|N_k - 2κF_h(k)| ≤ C(L + 1/R + h)·2κF_h(k)`, uniformly over the class `GridHyp` (the proof of
  `taper_one_lip_unif`, which is the case `L ≍ h`, `R ≍ 1/h`).
-/

open MeasureTheory Filter
open scoped Real Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace GaussianLean.TaperGrid
open Complex Set GaussianLean.Taper GaussianLean.Poisson

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`lem:taper`(1) with rate, general Lipschitz scale**: there is `C` (depending only on the class constants, `χ`
and `δ`) with `|N_k - 2κF_h(k)| ≤ C(L + 1/R + h)·2κF_h(k)` whenever `F_h` is `L`-Lipschitz relative to `F_h(k)` on
`B(k, R)`. -/
theorem taper_one_lip_gen {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k ∈ Chd h δ, ∀ L R : ℝ, 0 ≤ L → 0 < R → LipAt (F h) L R k →
        |Nk (F h) h χ k - twoKappa χ * F h k| ≤ C * (L + 1 / R + h) * (twoKappa χ * F h k) := by
  have hN0 : 0 < ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := integral_norm_sq_chiHat_pos hχ hne
  have hκ : twoKappa χ = ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := by rw [integral_norm_sq_chiHat hχ]; rfl
  set N0 := ∫ ζ, ‖chiHat χ ζ‖ ^ 2
  set W := ∫ ζ, (1 + ‖ζ‖) ^ (2 * β) * ‖chiHat χ ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  set W1 := ∫ ζ, (1 + ‖ζ‖) ^ (1 : ℝ) * ‖chiHat χ ζ‖ ^ 2
  have hW1 : 0 ≤ W1 := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (β + 1) (by linarith)
  obtain ⟨CT, hCT, htau⟩ := tauT_le hχ (2 * β) 1 zero_le_one
  set K := W1 + (Cf + 1) * CT + (Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0)
  have hK : 0 ≤ K := by positivity
  refine ⟨K / N0, by positivity, fun F hF h hh hh1 k hk L R hL hR hlip => ?_⟩
  rw [hκ]
  have hFh := hF.ratio h hh hh1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  have htail : ∀ R : ℝ, 0 < R → tauT χ (2 * β) R ≤ CT / R := fun R hR =>
    (htau R hR.le).trans (by
      have := one_add_rpow_neg_one_le hR
      calc CT * (1 + R) ^ (-(1 : ℝ)) ≤ CT * (1 / R) := mul_le_mul_of_nonneg_left this hCT
        _ = CT / R := by ring)
  -- (a) `‖q_k‖²` versus `N0 F(k)`
  have hA : |qnorm (F h) (chiHat χ) k - F h k * N0| ≤ F h k * (L * W1 + (Cf + 1) * CT / R) := by
    have := qnorm_sub_le_lip hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k R L hL hlip
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hFk.le)
    have ht := htail R hR
    have ht' : (Cf + 1) * tauT χ (2 * β) R ≤ (Cf + 1) * (CT / R) :=
      mul_le_mul_of_nonneg_left ht (by linarith)
    have e : (Cf + 1) * (CT / R) = (Cf + 1) * CT / R := by ring
    change L * W1 + (Cf + 1) * tauT χ (2 * β) R ≤ _
    linarith
  -- (b) `∫_{C_h} F|q_k|²` versus `‖q_k‖²`
  obtain ⟨hB0, hB1⟩ := qnorm_sub_Ik hFh hχ hk
  have hB : qnorm (F h) (chiHat χ) k - Ik (F h) h χ k ≤ F h k * (h * (Cf * CT / (δ * π))) := by
    refine hB1.trans ?_
    have ht := htail (δ * π / h) (by positivity)
    have e : CT / (δ * π / h) = h * (CT / (δ * π)) := by field_simp
    rw [e] at ht
    calc Cf * F h k * tauT χ (2 * β) (δ * π / h) ≤ Cf * F h k * (h * (CT / (δ * π))) := by gcongr
      _ = F h k * (h * (Cf * CT / (δ * π))) := by ring
  -- (c) `‖Φa^k‖²` versus `∫_{C_h} F|q_k|²`
  have hE : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ CE * h ^ (β + 1) :=
    fun ω hω => halias h hh hh1 ω k hω hk
  have hC' := abs_Nk_sub_Ik hFh hχ hh k hE hh
  have hQle := qnorm_le hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k
  have hIkle : Ik (F h) h χ k ≤ Cf * F h k * W := by linarith
  have hc2 : (1 + 1 / h) * (CE * h ^ (β + 1)) ^ 2 * (∫ ω in Ch h, F h ω) ≤
      F h k * (h * (2 * CE ^ 2 * CI / c0)) := by
    have hpow : h ^ (β + 1) = h ^ β * h := by rw [Real.rpow_add hh, Real.rpow_one]
    have hFk' : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hh1 k hkC
    have h2b : h ^ (2 * β) = (h ^ β) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; ring_nf
    have hhb : 0 ≤ h ^ β := Real.rpow_nonneg hh.le β
    have hIF := hF.intC h hh hh1
    have h1h : (1 + 1 / h) * h ≤ 2 := by
      rw [add_mul, one_div, inv_mul_cancel₀ hh.ne']; linarith
    calc (1 + 1 / h) * (CE * h ^ (β + 1)) ^ 2 * (∫ ω in Ch h, F h ω)
        ≤ (1 + 1 / h) * (CE * h ^ (β + 1)) ^ 2 * CI :=
          mul_le_mul_of_nonneg_left hIF (by positivity)
      _ = ((1 + 1 / h) * h) * (h * (h ^ β) ^ 2 * (CE ^ 2 * CI)) := by rw [hpow]; ring
      _ ≤ 2 * (h * (h ^ β) ^ 2 * (CE ^ 2 * CI)) := by gcongr
      _ = h * (2 * CE ^ 2 * CI / c0) * (c0 * h ^ (2 * β)) := by rw [h2b]; field_simp
      _ ≤ h * (2 * CE ^ 2 * CI / c0) * F h k := by gcongr
      _ = F h k * (h * (2 * CE ^ 2 * CI / c0)) := by ring
  have hCtot : |Nk (F h) h χ k - Ik (F h) h χ k| ≤ F h k * (h * (Cf * W)) + F h k * (h * (2 * CE ^ 2 * CI / c0)) := by
    refine hC'.trans ?_
    have : h * Ik (F h) h χ k ≤ F h k * (h * (Cf * W)) := by
      calc h * Ik (F h) h χ k ≤ h * (Cf * F h k * W) := mul_le_mul_of_nonneg_left hIkle hh.le
        _ = _ := by ring
    linarith
  have hfin : |Nk (F h) h χ k - N0 * F h k| ≤ F h k * (L * W1 + (Cf + 1) * CT / R +
      h * (Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0)) := by
    have e : Nk (F h) h χ k - N0 * F h k = (Nk (F h) h χ k - Ik (F h) h χ k) -
        (qnorm (F h) (chiHat χ) k - Ik (F h) h χ k) + (qnorm (F h) (chiHat χ) k - F h k * N0) := by ring
    rw [e]
    have h1 := abs_le.mp hCtot
    have h2 := abs_le.mp hA
    rw [abs_le]; constructor <;> nlinarith
  refine hfin.trans ?_
  have hR' : 0 < 1 / R := by positivity
  have hX1 : 0 ≤ (Cf + 1) * CT := by positivity
  have hX2 : 0 ≤ Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0 := by positivity
  have hK1 : W1 ≤ K := by simp only [K]; linarith
  have hK2 : (Cf + 1) * CT ≤ K := by simp only [K]; linarith
  have hK3 : Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0 ≤ K := by simp only [K]; linarith
  have b1 : L * W1 ≤ L * K := mul_le_mul_of_nonneg_left hK1 hL
  have b2 : (Cf + 1) * CT / R ≤ 1 / R * K := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hK2 hR'.le
  have b3 : h * (Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0) ≤ h * K :=
    mul_le_mul_of_nonneg_left hK3 hh.le
  calc F h k * (L * W1 + (Cf + 1) * CT / R + h * (Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0))
      ≤ F h k * ((L + 1 / R + h) * K) := by
        refine mul_le_mul_of_nonneg_left ?_ hFk.le; nlinarith
    _ = K / N0 * (L + 1 / R + h) * (N0 * F h k) := by field_simp

end GaussianLean.TaperGrid

namespace GaussianLean

open MeasureTheory

variable {d : ℕ}

/-- **Relative Lipschitz bound of a folded density** (`lem:fold` for differences): if `c w_s ≤ G ≤ C w_s`, `s > d`,
and `|G(x+z) - G(x)| ≤ A|z|(1+|x|)^{-s-1}` for `|z| ≤ ρ(1+|x|)`, then on the cell `|y| ≤ π/h`
`|G_h(z+y) - G_h(y)| ≤ (A K/c)(1+|y|)^{-1}|z| G_h(y)` for `|z| ≤ ρ(1+|y|)`, `K = foldOneConst 1 (s+1) d`
(the Lipschitz bound of `G` is only needed on `|x| ≥ X₀`, and then `|y| ≥ X₀` is required). -/
theorem foldSum_relLip {G : (Fin d → ℝ) → ℝ} {c C A s h ρ X₀ : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ G η) (hhi : ∀ η, G η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hlip : ∀ x z : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖z‖ ≤ ρ * (1 + ‖x‖) →
      |G (x + z) - G x| ≤ A * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)))
    {y : Fin d → ℝ} (hy : ‖y‖ ≤ π / h) (hyX : X₀ ≤ ‖y‖) {z : Fin d → ℝ} (hz : ‖z‖ ≤ ρ * (1 + ‖y‖)) :
    |foldSum h G (z + y) - foldSum h G y| ≤
      (A * foldOneConst 1 (s + 1) d / c) / (1 + ‖y‖) * ‖z‖ * foldSum h G y := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hG0 : ∀ η, 0 ≤ G η := fun η => le_trans (by positivity) (hlo η)
  set a := 2 * π / h
  have S1 := summable_fold_of_le hh hs hG0 hhi (z + y)
  have S0 := summable_fold_of_le hh hs hG0 hhi y
  set B : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-(s + 1))
  have hBlo : ∀ η, 1 * (1 + ‖η‖) ^ (-(s + 1)) ≤ B η := fun η => by simp [B]
  have hBhi : ∀ η, B η ≤ 1 * (1 + ‖η‖) ^ (-(s + 1)) := fun η => by simp [B]
  have hs1 : (d : ℝ) < s + 1 := by linarith
  have SB := summable_fold_of_le hh hs1 (fun η => by positivity) hBhi y
  have hterm : ∀ q : Fin d → ℤ, |G ((z + y) + a • intVec q) - G (y + a • intVec q)| ≤
      A * ‖z‖ * B (y + a • intVec q) := by
    intro q
    have e : (z + y) + a • intVec q = (y + a • intVec q) + z := by abel
    rw [e]
    have := norm_le_norm_alias hh hy q
    apply hlip _ _ (hyX.trans this)
    have hρ : 0 ≤ ρ := by
      by_contra hn; push Not at hn
      have : ρ * (1 + ‖y‖) < 0 := mul_neg_of_neg_of_pos hn (by positivity)
      linarith [norm_nonneg z]
    calc ‖z‖ ≤ ρ * (1 + ‖y‖) := hz
      _ ≤ ρ * (1 + ‖y + a • intVec q‖) := by gcongr
  have hSd : Summable fun q : Fin d → ℤ => |G ((z + y) + a • intVec q) - G (y + a • intVec q)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (SB.mul_left (A * ‖z‖))
  have hdiff : foldSum h G (z + y) - foldSum h G y =
      ∑' q, (G ((z + y) + a • intVec q) - G (y + a • intVec q)) := (S1.tsum_sub S0).symm
  have hK := (fold_one one_pos hBlo hBhi hs1 hh hh1 y).2
  have hF := (fold_one hc hlo hhi hs hh hh1 y).1
  rw [mEnv_eq_wEnv hh hy] at hK hF
  simp only [wEnv] at hK hF
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have hpow : (1 + ‖y‖) ^ (-(s + 1)) = (1 + ‖y‖) ^ (-s) / (1 + ‖y‖) := by
    rw [show -(s + 1) = -s - 1 by ring, Real.rpow_sub_one hy1.ne']
  rw [hdiff]
  calc |∑' q, (G ((z + y) + a • intVec q) - G (y + a • intVec q))|
      ≤ ∑' q, |G ((z + y) + a • intVec q) - G (y + a • intVec q)| := by
        have := norm_tsum_le_tsum_norm (f := fun q => G ((z + y) + a • intVec q) - G (y + a • intVec q))
          (by simpa only [Real.norm_eq_abs] using hSd)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' q, A * ‖z‖ * B (y + a • intVec q) := hSd.tsum_le_tsum hterm (SB.mul_left _)
    _ = A * ‖z‖ * foldSum h B y := by rw [tsum_mul_left]; rfl
    _ ≤ A * ‖z‖ * (foldOneConst 1 (s + 1) d * (1 + ‖y‖) ^ (-(s + 1))) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (A * foldOneConst 1 (s + 1) d / c) / (1 + ‖y‖) * ‖z‖ * (c * (1 + ‖y‖) ^ (-s)) := by
        rw [hpow]; field_simp
    _ ≤ _ := by
        have hK0 : 0 ≤ foldOneConst 1 (s + 1) d := foldOneConst_nonneg zero_le_one
        exact mul_le_mul_of_nonneg_left hF (by positivity)

/-- **Lipschitz bound for the bracket** `(1+|x|)^{-s}` at its order: `|(1+|x+z|)^{-s} - (1+|x|)^{-s}| ≤
s 2^{s+1}|z|(1+|x|)^{-s-1}` for `|z| ≤ (1+|x|)/2`. -/
lemma bracket_lip {V : Type*} [SeminormedAddCommGroup V] {s : ℝ} (hs : 0 ≤ s) (x z : V)
    (hz : ‖z‖ ≤ (1 + ‖x‖) / 2) :
    |(1 + ‖x + z‖) ^ (-s) - (1 + ‖x‖) ^ (-s)| ≤ s * 2 ^ (s + 1) * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) := by
  set a := 1 + ‖x‖
  set b := 1 + ‖x + z‖
  have ha : 0 < a := by positivity
  have hab : |b - a| ≤ ‖z‖ := by
    have := abs_norm_sub_norm_le (x + z) x
    simp only [a, b, add_sub_add_left_eq_sub, add_sub_cancel_left] at this ⊢; exact this
  have hb : a / 2 ≤ b := by have := (abs_le.1 hab).1; linarith
  set I := Set.Ici (a / 2)
  have hconv : Convex ℝ I := convex_Ici _
  have hdiff : ∀ t ∈ I, DifferentiableAt ℝ (fun t : ℝ => t ^ (-s)) t := fun t ht =>
    Real.differentiableAt_rpow_const_of_ne (-s) (lt_of_lt_of_le (by positivity : (0:ℝ) < a / 2) ht).ne'
  have hbound : ∀ t ∈ I, ‖deriv (fun t : ℝ => t ^ (-s)) t‖ ≤ s * (a / 2) ^ (-s - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    rw [Real.deriv_rpow_const, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)) hs
  have hmv := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound (show a ∈ I by simp [I]; linarith)
    (show b ∈ I from hb)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  refine hmv.trans ?_
  have e : (a / 2) ^ (-s - 1) = 2 ^ (s + 1) * a ^ (-(s + 1)) := by
    rw [Real.div_rpow ha.le (by norm_num), show -s - 1 = -(s + 1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  rw [e]
  have : 0 ≤ s * (2 ^ (s + 1) * a ^ (-(s + 1))) := by positivity
  calc s * (2 ^ (s + 1) * a ^ (-(s + 1))) * |b - a| ≤ s * (2 ^ (s + 1) * a ^ (-(s + 1))) * ‖z‖ :=
        mul_le_mul_of_nonneg_left hab this
    _ = _ := by ring

end GaussianLean

namespace Microergodic.GridModelPaper

open GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson CompanionLoc Metric

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma foldOneConst_pos {C s : ℝ} (hC : 0 < C) : 0 < foldOneConst C s d := by
  unfold foldOneConst
  have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => by positivity
  positivity

set_option maxHeartbeats 1000000 in
/-- **The signed smoothing lemma on the grid, with rate**: for an even measurable symbol `g` with
`|g| ≤ A(1+|ω|)^{-s}`, `s > d`, and `|g(ω+ζ) - g(ω)| ≤ A|ζ|(1+|ω|)^{-s-1}` for `|ζ| ≤ (1+|ω|)/2`,
`|B^h_g(k) - (2π)^d‖χ‖² g_h(k)| ≤ C|k|^{-s-1}` for `h_N ≤ 1`, `k ∈ 𝒦_N` (the Lipschitz bound is only needed on
`|ω| ≥ X₀`, and then `|k| ≥ (1+d)X₀`). -/
theorem gridB_smooth_rate {g : Freq d → ℝ} {s A X₀ : ℝ} (hs : (d : ℝ) < s) (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) (hgb : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s))
    (hgl : ∀ ω ζ : Freq d, X₀ ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |g (ω + ζ) - g ω| ≤ A * ‖ζ‖ * (1 + ‖ω‖) ^ (-(s + 1))) :
    ∃ C, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, (1 + d) * X₀ ≤ ‖freqPt D.L k‖ →
      |gridB g D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (gE g) (freqPt D.L k)| ≤ C * ‖freqPt D.L k‖ ^ (-(s + 1)) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set A' := max A 1 with hA'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hA'0 : 0 < A' := by linarith
  have hAA : A ≤ A' := le_max_left _ _
  set W : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-s) with hW
  have hW0 : ∀ y, 0 ≤ W y := fun y => by positivity
  have hgE : ∀ y, gE g y = g (WithLp.toLp 2 y) := gE_of_even hge
  have hgW : ∀ y, |gE g y| ≤ A' * W y := by
    intro y
    rw [hgE]
    refine (hgb _).trans ?_
    have h1 : ‖y‖ ≤ ‖(WithLp.toLp 2 y : Freq d)‖ := norm_le_norm_toLp y
    have h2 : (1 + ‖(WithLp.toLp 2 y : Freq d)‖) ^ (-s) ≤ W y :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    exact mul_le_mul (le_max_left _ _) h2 (by positivity) hA'0.le
  -- the positive density `P = g + 2A'w`
  set P : Freq d → ℝ := fun ω => g ω + (2 * A') * wE s ω with hP
  have hgi : Integrable g := by
    refine ((integrable_bracket hs).const_mul A).mono' hgm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hgb ω
  have hwi : Integrable (wE (d := d) s) := wE_int hs
  have hPi : Integrable P := hgi.add (hwi.const_mul _)
  have hPm : Measurable P := hgm.add ((wE_meas s).const_mul _)
  have hPe : ∀ ω, P (-ω) = P ω := fun ω => by simp only [hP, hge, wE_even]
  have hPE : ∀ y, gE P y = gE g y + 2 * A' * W y := by
    intro y; rw [gE_of_even hPe, hgE]; simp only [hP, wE, hW]
  have hPlo : ∀ y, A' * (1 + ‖y‖) ^ (-s) ≤ gE P y := by
    intro y; rw [hPE]; have := (abs_le.1 (hgW y)).1; simp only [hW] at this ⊢; linarith
  have hPhi : ∀ y, gE P y ≤ (3 * A') * (1 + ‖y‖) ^ (-s) := by
    intro y; rw [hPE]; have := (abs_le.1 (hgW y)).2; simp only [hW] at this ⊢; linarith
  have hWlo : ∀ y, 1 * (1 + ‖y‖) ^ (-s) ≤ gE (wE (d := d) s) y := fun y => by rw [gE_wE, one_mul]
  have hWhi : ∀ y, gE (wE (d := d) s) y ≤ 1 * (1 + ‖y‖) ^ (-s) := fun y => by rw [gE_wE, one_mul]
  have hPEm : Measurable (gE P) := by
    have e : gE P = fun y => P (WithLp.toLp 2 y) := funext (gE_of_even hPe)
    rw [e]; exact hPm.comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hWEm : Measurable (gE (wE (d := d) s)) := by
    have : gE (wE (d := d) s) = W := funext fun y => gE_wE s y
    rw [this]
    exact ((continuous_norm.const_add 1).rpow_const fun _ => Or.inl (by positivity)).measurable
  have hFP := gridHyp_foldE hA'0 hPlo hPhi hs hPEm
  have hFW := gridHyp_foldE one_pos hWlo hWhi hs hWEm
  -- Lipschitz bounds in the sup norm, on `|z| ≤ ρ(1+|x|)`
  set ρ : ℝ := 1 / (2 * (1 + d))
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    simp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  set AW := s * 2 ^ (s + 1)
  have hAW : 0 ≤ AW := by positivity
  have hWlip : ∀ x z : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖z‖ ≤ ρ * (1 + ‖x‖) →
      |gE (wE (d := d) s) (x + z) - gE (wE (d := d) s) x| ≤ AW * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) := by
    intro x z _ hz
    rw [gE_wE, gE_wE]
    exact bracket_lip hs0 x z (hz.trans (by nlinarith [norm_nonneg x]))
  set AP := A' * (1 + d) + 2 * A' * AW
  have hAP : 0 ≤ AP := by positivity
  have hPlip : ∀ x z : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖z‖ ≤ ρ * (1 + ‖x‖) →
      |gE P (x + z) - gE P x| ≤ AP * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) := by
    intro x z hxX hz
    have hW' := hWlip x z hxX hz
    rw [gE_wE, gE_wE] at hW'
    rw [hPE, hPE, hgE, hgE, WithLp.toLp_add]
    have hzx : ‖(WithLp.toLp 2 z : Freq d)‖ ≤ (1 + ‖(WithLp.toLp 2 x : Freq d)‖) / 2 := by
      have h1 := norm_toLp_le z
      have h2 := norm_le_norm_toLp (ι := Fin d) x
      have h3 : (1 + d) * ‖z‖ ≤ (1 + ‖x‖) / 2 := by
        have := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 1 + d)
        calc (1 + d) * ‖z‖ ≤ (1 + d) * (ρ * (1 + ‖x‖)) := this
          _ = (1 + ‖x‖) / 2 := by simp only [ρ]; field_simp
      linarith
    have hg1 := hgl _ _ (hxX.trans (norm_le_norm_toLp (ι := Fin d) x)) hzx
    have hb1 : (1 + ‖(WithLp.toLp 2 x : Freq d)‖) ^ (-(s + 1)) ≤ (1 + ‖x‖) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toLp (ι := Fin d) x]) (by linarith)
    have hg2 : |g (WithLp.toLp 2 x + WithLp.toLp 2 z) - g (WithLp.toLp 2 x)| ≤
        A' * (1 + d) * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) := by
      refine hg1.trans ?_
      have hA0 : 0 ≤ A' := hA'0.le
      calc A * ‖(WithLp.toLp 2 z : Freq d)‖ * (1 + ‖(WithLp.toLp 2 x : Freq d)‖) ^ (-(s + 1))
          ≤ A' * ((1 + d) * ‖z‖) * (1 + ‖x‖) ^ (-(s + 1)) := by
            have hA0' : 0 ≤ A := by
              have := (abs_nonneg (g 0)).trans (hgb 0); simp at this; linarith [this]
            gcongr
            exact norm_toLp_le z
        _ = A' * (1 + d) * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) := by ring
    simp only [hW]
    calc |g (WithLp.toLp 2 x + WithLp.toLp 2 z) + 2 * A' * (1 + ‖x + z‖) ^ (-s) -
          (g (WithLp.toLp 2 x) + 2 * A' * (1 + ‖x‖) ^ (-s))|
        ≤ |g (WithLp.toLp 2 x + WithLp.toLp 2 z) - g (WithLp.toLp 2 x)| +
          2 * A' * |(1 + ‖x + z‖) ^ (-s) - (1 + ‖x‖) ^ (-s)| := by
          rw [show g (WithLp.toLp 2 x + WithLp.toLp 2 z) + 2 * A' * (1 + ‖x + z‖) ^ (-s) -
            (g (WithLp.toLp 2 x) + 2 * A' * (1 + ‖x‖) ^ (-s)) = (g (WithLp.toLp 2 x + WithLp.toLp 2 z) -
            g (WithLp.toLp 2 x)) + 2 * A' * ((1 + ‖x + z‖) ^ (-s) - (1 + ‖x‖) ^ (-s)) by ring]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A')]
      _ ≤ A' * (1 + d) * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) +
          2 * A' * (AW * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1))) := by gcongr
      _ = AP * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1)) := by simp only [AP]; ring
  -- the taper constants
  have hδ : (0 : ℝ) < 1 - D.c := by linarith
  have hδ1 : 1 - D.c ≤ 1 := by linarith
  obtain ⟨CP, hCP, HP⟩ := taper_one_lip_gen (β := s / 2) (c0 := A' * (1 + π) ^ (-s))
    (CI := foldOneConst (3 * A') s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s)) (by positivity)
    (div_pos (foldOneConst_pos M (by positivity : (0:ℝ) < 3 * A')) hA'0) (by positivity)
    (mul_nonneg (foldOneConst_pos M (by positivity : (0:ℝ) < 3 * A')).le
      (integral_nonneg fun x => by positivity)) M.isTaper (GridModelPaper.chi_ne M) hδ hδ1
  obtain ⟨CW, hCW, HW⟩ := taper_one_lip_gen (β := s / 2) (c0 := 1 * (1 + π) ^ (-s))
    (CI := foldOneConst 1 s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s)) (by positivity)
    (div_pos (foldOneConst_pos M one_pos) one_pos) (by positivity)
    (mul_nonneg (foldOneConst_pos M one_pos).le (integral_nonneg fun x => by positivity))
    M.isTaper (GridModelPaper.chi_ne M) hδ hδ1
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2) with hcχ
  have hcχ0 : 0 ≤ cχ := by positivity
  set K1 := foldOneConst (3 * A') s d
  set K2 := foldOneConst 1 s d
  have hK1 : 0 ≤ K1 := foldOneConst_nonneg (by positivity)
  have hK2 : 0 ≤ K2 := foldOneConst_nonneg zero_le_one
  set KP := foldOneConst 1 (s + 1) d
  have hKP : 0 ≤ KP := foldOneConst_nonneg zero_le_one
  set X := (AP * KP / A' + AW * KP / 1) * (1 + d) + (1 + d) / ρ + D.c * π
  have hX : 0 ≤ X := by positivity
  refine ⟨(CP + 2 * A' * CW) * X * cχ * (K1 + K2) * (1 + d) ^ s, fun N hh1 k hk hkX => ?_⟩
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
  have hyX : X₀ ≤ ‖y‖ := by
    by_contra hn; push Not at hn
    have : (1 + d) * ‖y‖ < (1 + d) * X₀ := mul_lt_mul_of_pos_left hn (by positivity)
    linarith
  -- the Lipschitz radius and constants
  set R := ρ * ‖kk‖ / (1 + d)
  have hR : 0 < R := by positivity
  have hRy : ∀ ζ : Freq d, ‖ζ‖ ≤ R → ‖WithLp.ofLp ζ‖ ≤ ρ * (1 + ‖y‖) := by
    intro ζ hζ
    have h1 : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖ := by simpa using MLEJets.PcLower.norm_ofLp_le ζ
    have h2 : R ≤ ρ * (1 + ‖y‖) := by
      simp only [R]; rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hinv : 1 / (1 + ‖y‖) ≤ (1 + d) / ‖kk‖ := by
    rw [div_le_div_iff₀ hy1 hk0]; nlinarith
  have hLipF : ∀ (G : (Fin d → ℝ) → ℝ) (c C AG : ℝ), 0 < c → (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ G η) →
      (∀ η, G η ≤ C * (1 + ‖η‖) ^ (-s)) → 0 ≤ AG →
      (∀ x z : Fin d → ℝ, X₀ ≤ ‖x‖ → ‖z‖ ≤ ρ * (1 + ‖x‖) →
        |G (x + z) - G x| ≤ AG * ‖z‖ * (1 + ‖x‖) ^ (-(s + 1))) →
      LipAt (foldE (D.h N) G) ((AG * KP / c) / (1 + ‖y‖)) R kk := by
    intro G c C AG hcG hlo hhi hAG hlip ζ hζ
    have := foldSum_relLip hcG hlo hhi hs hh hh1 hAG hlip hyk hyX (hRy ζ hζ)
    have hz : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖ := by simpa using MLEJets.PcLower.norm_ofLp_le ζ
    have hF0 : 0 ≤ foldSum (D.h N) G y :=
      le_trans (mul_nonneg hcG.le (mEnv_nonneg _ _ _)) (fold_one hcG hlo hhi hs hh hh1 y).1
    simp only [foldE, WithLp.ofLp_add]
    refine this.trans ?_
    have : 0 ≤ (AG * KP / c) / (1 + ‖y‖) := by positivity
    calc (AG * KP / c) / (1 + ‖y‖) * ‖WithLp.ofLp ζ‖ * foldSum (D.h N) G y
        ≤ (AG * KP / c) / (1 + ‖y‖) * ‖ζ‖ * foldSum (D.h N) G y := by gcongr
      _ = _ := rfl
  have LP := hLipF (gE P) A' (3 * A') AP hA'0 hPlo hPhi hAP hPlip
  have LW := hLipF (gE (wE (d := d) s)) 1 1 AW one_pos hWlo hWhi hAW hWlip
  have A1 := HP (fun h => foldE h (gE P)) hFP (D.h N) hh hh1 kk hkC (AP * KP / A' / (1 + ‖y‖)) R (by positivity) hR LP
  have A2 := HW (fun h => foldE h (gE (wE (d := d) s))) hFW (D.h N) hh hh1 kk hkC (AW * KP / 1 / (1 + ‖y‖)) R (by positivity) hR LW
  simp only [twoKappa] at A1 A2
  rw [← hcχ] at A1 A2
  -- the rate factor
  have hfac : ∀ c' : ℝ, 0 ≤ c' → c' ≤ AP * KP / A' + AW * KP / 1 →
      c' / (1 + ‖y‖) + 1 / R + D.h N ≤ X / ‖kk‖ := by
    intro c' hc0' hc'
    have t1 : c' / (1 + ‖y‖) ≤ (AP * KP / A' + AW * KP / 1) * (1 + d) / ‖kk‖ := by
      calc c' / (1 + ‖y‖) = c' * (1 / (1 + ‖y‖)) := by ring
        _ ≤ (AP * KP / A' + AW * KP / 1) * ((1 + d) / ‖kk‖) := mul_le_mul hc' hinv (by positivity) (by positivity)
        _ = _ := by ring
    have t2 : 1 / R = (1 + d) / ρ / ‖kk‖ := by
      simp only [R]; field_simp
    have t3 : D.h N ≤ D.c * π / ‖kk‖ := by
      rw [le_div_iff₀ hk0]; rw [le_div_iff₀ hh] at hkle; linarith
    calc c' / (1 + ‖y‖) + 1 / R + D.h N ≤ (AP * KP / A' + AW * KP / 1) * (1 + d) / ‖kk‖ +
          (1 + d) / ρ / ‖kk‖ + D.c * π / ‖kk‖ := by rw [t2]; linarith
      _ = X / ‖kk‖ := by simp only [X]; field_simp
  have f1 := hfac (AP * KP / A') (by positivity) (le_add_of_nonneg_right (by positivity))
  have f2 := hfac (AW * KP / 1) (by positivity) (le_add_of_nonneg_left (by positivity))
  -- the variances as `N_k`
  have hfdP : FoldDens (D.h N) (gE P) := MLEJets.FarGrid.foldDens_of_bounds hA'0 hPlo hPhi hs hPEm
    (fun y => by rw [gE_of_even hPe, gE_of_even hPe, WithLp.toLp_neg, hPe]) hh hh1
  have hfdW : FoldDens (D.h N) (gE (wE (d := d) s)) := MLEJets.FarGrid.foldDens_of_bounds one_pos hWlo hWhi hs hWEm
    (fun y => by rw [gE_wE, gE_wE, norm_neg]) hh hh1
  have eP := gridB_eq_Nk hPi hh (M.design.pts_inj N) (M.chi_off N) hfdP kk
  have eW := gridB_eq_Nk hwi hh (M.design.pts_inj N) (M.chi_off N) hfdW kk
  have eB := gridB_add_smul hgi hwi (2 * A') D.χ (D.h N) (D.t N) kk
  have hsg : Summable fun q : Fin d → ℤ => gE g (y + (2 * π / D.h N) • intVec q) := by
    have h1 := summable_fold_of_le hh hs (fun η => le_trans (by positivity) (hPlo η)) hPhi y
    have h2 := (summable_fold_of_le hh hs (fun η => le_trans (by positivity) (hWlo η)) hWhi y).mul_left (2 * A')
    refine (h1.sub h2).congr fun q => ?_
    rw [hPE, gE_wE]; simp only [hW]; ring
  have eF : foldE (D.h N) (gE P) kk =
      foldE (D.h N) (gE g) kk + 2 * A' * foldE (D.h N) (gE (wE (d := d) s)) kk := by
    simp only [foldE, foldSum]
    rw [← tsum_mul_left, ← hsg.tsum_add
      ((summable_fold_of_le hh hs (fun η => le_trans (by positivity) (hWlo η)) hWhi y).mul_left (2 * A'))]
    congr 1; funext q; rw [hPE, gE_wE]
  have hm : mEnv (D.h N) s y = (1 + ‖y‖) ^ (-s) := mEnv_eq_wEnv hh hyk
  have hmk : (1 + ‖y‖) ^ (-s) ≤ (1 + d) ^ s * ‖kk‖ ^ (-s) := by
    have := wE_le s hs0 kk
    refine this.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith)) (by positivity))
  have FP := (fold_one hA'0 hPlo hPhi hs hh hh1 y).2
  have FW := (fold_one one_pos hWlo hWhi hs hh hh1 y).2
  have FP0 : 0 ≤ foldE (D.h N) (gE P) kk :=
    le_trans (mul_nonneg hA'0.le (mEnv_nonneg _ _ _)) (fold_one hA'0 hPlo hPhi hs hh hh1 y).1
  have FW0 : 0 ≤ foldE (D.h N) (gE (wE (d := d) s)) kk :=
    le_trans (mul_nonneg zero_le_one (mEnv_nonneg _ _ _)) (fold_one one_pos hWlo hWhi hs hh hh1 y).1
  rw [hm] at FP FW
  have FP' : foldE (D.h N) (gE P) kk ≤ K1 * (1 + ‖y‖) ^ (-s) := FP
  have FW' : foldE (D.h N) (gE (wE (d := d) s)) kk ≤ K2 * (1 + ‖y‖) ^ (-s) := FW
  have hBg : gridB g D.χ (D.h N) (D.t N) kk =
      gridB P D.χ (D.h N) (D.t N) kk - 2 * A' * gridB (wE s) D.χ (D.h N) (D.t N) kk := by
    rw [show P = fun ω => g ω + 2 * A' * wE s ω from rfl, eB]; ring
  have hfg : foldE (D.h N) (gE g) kk =
      foldE (D.h N) (gE P) kk - 2 * A' * foldE (D.h N) (gE (wE (d := d) s)) kk := by
    rw [eF]; ring
  rw [hBg, hfg, eP, eW]
  set FPk := foldE (D.h N) (gE P) kk
  set FWk := foldE (D.h N) (gE (wE (d := d) s)) kk
  have hkk : ‖kk‖ ^ (-s) / ‖kk‖ = ‖kk‖ ^ (-(s + 1)) := by
    rw [show -(s + 1) = -s - 1 by ring, Real.rpow_sub_one hk0.ne']
  have hXk : 0 ≤ X / ‖kk‖ := by positivity
  have B1 : |Nk (foldE (D.h N) (gE P)) (D.h N) D.χ kk - cχ * FPk| ≤ CP * (X / ‖kk‖) * (cχ * FPk) :=
    A1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f1 hCP) (by positivity))
  have B2 : |Nk (foldE (D.h N) (gE (wE s))) (D.h N) D.χ kk - cχ * FWk| ≤ CW * (X / ‖kk‖) * (cχ * FWk) :=
    A2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f2 hCW) (by positivity))
  have hy0 : 0 ≤ (1 + ‖y‖) ^ (-s) := by positivity
  have hFPk : FPk ≤ (K1 + K2) * ((1 + d) ^ s * ‖kk‖ ^ (-s)) := by nlinarith
  have hFWk : FWk ≤ (K1 + K2) * ((1 + d) ^ s * ‖kk‖ ^ (-s)) := by nlinarith
  calc |Nk (foldE (D.h N) (gE P)) (D.h N) D.χ kk -
          2 * A' * Nk (foldE (D.h N) (gE (wE s))) (D.h N) D.χ kk - cχ * (FPk - 2 * A' * FWk)|
      = |(Nk (foldE (D.h N) (gE P)) (D.h N) D.χ kk - cχ * FPk) -
          2 * A' * (Nk (foldE (D.h N) (gE (wE s))) (D.h N) D.χ kk - cχ * FWk)| := by ring_nf
    _ ≤ CP * (X / ‖kk‖) * (cχ * FPk) + 2 * A' * (CW * (X / ‖kk‖) * (cχ * FWk)) := by
        refine (abs_sub _ _).trans (add_le_add B1 ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A')]
        exact mul_le_mul_of_nonneg_left B2 (by positivity)
    _ ≤ CP * (X / ‖kk‖) * (cχ * ((K1 + K2) * ((1 + d) ^ s * ‖kk‖ ^ (-s)))) +
        2 * A' * (CW * (X / ‖kk‖) * (cχ * ((K1 + K2) * ((1 + d) ^ s * ‖kk‖ ^ (-s))))) := by gcongr
    _ = (CP + 2 * A' * CW) * X * cχ * (K1 + K2) * (1 + d) ^ s * (‖kk‖ ^ (-s) / ‖kk‖) := by ring
    _ = _ := by rw [hkk]

end Microergodic.GridModelPaper
