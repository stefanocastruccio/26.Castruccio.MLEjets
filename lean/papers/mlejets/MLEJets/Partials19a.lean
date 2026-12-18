import MLEJets.GridTaper.FarSparse
import GaussianLean.Tapers.QnormLip
import MLEJets.PcNorm

/-!
# Round 19a: `lem:far-sparse` uniformly over the class, and `lem:pc-norm` assembled

## `lem:far-sparse` (`sec:far-brackets`)

The constants of `taper_two_unif`/`far_sparse_matrices_unif` depend only on the class constants
`β, C_f, c₀, C_I` (hypotheses (i), (iii), (iv), `GridHyp`), `χ`, `δ`, `M`; here also the diagonal:

* `taper_one_lip_unif`: **`O(h)` diagonal error**, uniformly over the class: if `F_h` is `Lh`-Lipschitz relative to
  `F_h(k)` on `B(k, r/h)` (the integrated form of the paper's `|∇ log g_h| ≤ Ch` on `B'_h`, `LipAt`), then
  `|‖Φa^k‖² - 2κF_h(k)| ≤ C h · 2κF_h(k)` (library input `qnorm_sub_le_lip`);
* `far_sparse_unif`: **`lem:far-sparse`** with `ε_n = C_M(a^{-M} + #S h^M) + C h`, `ε'_n = 0`, uniformly over the class:
  diagonal `O(h)`, `‖Ĉ - I‖`, `‖P̂‖`, `‖N(Ĉ,P̂) - I‖` (`far_real`).

Remaining inputs (named in the hypotheses): the Lipschitz bound `LipAt` at the points of `S` (`lem:fold`,
`lem:foldgen` applied to `∇g`) and `GridHyp` for `F_h = g_h`, `g ∈ 𝒢_h` (`lem:fold`(1)); the identification of
`E X_k \bar X_l`, `E X_k X_l` with `Pkl` (`eq:form`).

## `lem:pc-norm` (`part3`)

* `clm_expansion_change`: change of norming in an expansion for random vectors (both directions);
* `P3act_diag_tendsto_one`: `diag(r_n) → I` as operators when `r_n → 1` entrywise;
* `pc_norm`: **`lem:pc-norm`** from `P3_norming_change` (inputs `Δ(J* - J)Δ → 0`, `ΔJΔ → Γ`, i.e.
  `thm:nuislan`(a)), `Γₙ(η*) → Γ` invertible, `Z*_h = O_P(1)`: `Δ*Δ⁻¹ → I`, `Γ(η*) = Γ`, `Z_h(η*) = Z*_h + o_P(1)`,
  and the equivalence of the two expansions.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Relative Lipschitz bound of `F` at `k` on the ball of radius `R`: `|F(k+ζ) - F(k)| ≤ L|ζ| F(k)` for `|ζ| ≤ R`
(the integrated form of `|∇ log F| ≤ L` on `B(k,R)`, up to the factor `e^{LR}`). -/
def LipAt (F : E → ℝ) (L R : ℝ) (k : E) : Prop :=
  ∀ ζ : E, ‖ζ‖ ≤ R → |F (ζ + k) - F k| ≤ L * ‖ζ‖ * F k

set_option maxHeartbeats 1000000 in
/-- **`lem:taper`(1) with rate `O(h)`, uniformly over the class** (the diagonal of `lem:far-sparse`): given `L ≥ 0`,
`r > 0`, there are `C`, `h₀ > 0` depending only on `β, C_f, c₀, C_I, χ, δ, L, r` such that for every family `F` in
the class, `h ≤ h₀` and `k ∈ C_h^δ` with `LipAt (F h) (L h) (r/h) k`:
`|‖Φa^k‖² - 2κF_h(k)| ≤ C h · 2κF_h(k)`. -/
theorem taper_one_lip_unif {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∃ h0 > 0, ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, LipAt (F h) (L * h) (r / h) k →
        |Nk (F h) h χ k - twoKappa χ * F h k| ≤ C * h * (twoKappa χ * F h k) := by
  have hN0 : 0 < ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := integral_norm_sq_chiHat_pos hχ hne
  have hκ : twoKappa χ = ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := by rw [integral_norm_sq_chiHat hχ]; rfl
  set N0 := ∫ ζ, ‖chiHat χ ζ‖ ^ 2
  set W := ∫ ζ, (1 + ‖ζ‖) ^ (2 * β) * ‖chiHat χ ζ‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  set W1 := ∫ ζ, (1 + ‖ζ‖) ^ (1 : ℝ) * ‖chiHat χ ζ‖ ^ 2
  have hW1 : 0 ≤ W1 := integral_nonneg fun ζ => by have := one_add_norm_pos' ζ; positivity
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (β + 1) (by linarith)
  obtain ⟨CT, hCT, htau⟩ := tauT_le hχ (2 * β) 1 zero_le_one
  set K := L * W1 + (Cf + 1) * CT / r + Cf * CT / (δ * π) + Cf * W + 2 * CE ^ 2 * CI / c0
  have hK : 0 ≤ K := by positivity
  refine ⟨K / N0, by positivity, 1, one_pos, fun F hF h hh hh1 k hk hlip => ?_⟩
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
  have hA : |qnorm (F h) (chiHat χ) k - F h k * N0| ≤ F h k * (h * (L * W1 + (Cf + 1) * CT / r)) := by
    have := qnorm_sub_le_lip hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k (r / h) (L * h)
      (by positivity) hlip
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hFk.le)
    have ht := htail (r / h) (by positivity)
    have ht' : (Cf + 1) * tauT χ (2 * β) (r / h) ≤ (Cf + 1) * (CT / (r / h)) :=
      mul_le_mul_of_nonneg_left ht (by linarith)
    have e : (Cf + 1) * (CT / (r / h)) = h * ((Cf + 1) * CT / r) := by field_simp
    have : L * h * W1 = h * (L * W1) := by ring
    change L * h * W1 + (Cf + 1) * tauT χ (2 * β) (r / h) ≤ _
    nlinarith
  -- (b) `∫_{C_h} F|q_k|²` versus `‖q_k‖²`
  obtain ⟨hB0, hB1⟩ := qnorm_sub_Ik hFh hχ hk
  have hB : qnorm (F h) (chiHat χ) k - Ik (F h) h χ k ≤ F h k * (h * (Cf * CT / (δ * π))) := by
    refine hB1.trans ?_
    have ht := htail (δ * π / h) (by positivity)
    have e : CT / (δ * π / h) = h * (CT / (δ * π)) := by field_simp
    rw [e] at ht
    calc Cf * F h k * tauT χ (2 * β) (δ * π / h) ≤ Cf * F h k * (h * (CT / (δ * π))) := by gcongr
      _ = F h k * (h * (Cf * CT / (δ * π))) := by ring
  -- (c) `‖Φa^k‖²` versus `∫_{C_h} F|q_k|²`, with `ε = h`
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
  have hfin : |Nk (F h) h χ k - N0 * F h k| ≤ F h k * (h * K) := by
    have e : Nk (F h) h χ k - N0 * F h k = (Nk (F h) h χ k - Ik (F h) h χ k) -
        (qnorm (F h) (chiHat χ) k - Ik (F h) h χ k) + (qnorm (F h) (chiHat χ) k - F h k * N0) := by ring
    rw [e]
    have h1 := abs_le.mp hCtot
    have h2 := abs_le.mp hA
    have eK : F h k * (h * K) = F h k * (h * (Cf * W)) + F h k * (h * (2 * CE ^ 2 * CI / c0)) +
        F h k * (h * (Cf * CT / (δ * π))) + F h k * (h * (L * W1 + (Cf + 1) * CT / r)) := by
      simp only [K]; ring
    rw [eK, abs_le]; constructor <;> linarith
  calc |Nk (F h) h χ k - N0 * F h k| ≤ F h k * (h * K) := hfin
    _ = K / N0 * h * (N0 * F h k) := by field_simp

/-- **`lem:far-sparse`, uniformly over the class**: for `M > d`, `L ≥ 0`, `r > 0` there are `C`, `C_d`, `h₀ > 0`
depending only on `β, C_f, c₀, C_I` (hypotheses (i), (iii), (iv)), `χ`, `δ`, `M`, `L`, `r`, such that for every family
`F` in the class, `h ≤ h₀`, `a > 0` and finite `S ⊂ C_h^δ` with `F_h` even and `LipAt (F h) (Lh) (r/h)` at `±k`
(`k ∈ S`), distinct points differing by `a q` and `-l - k ∈ aℤ^d∖{0}`:
the diagonal relative error is `≤ C_d h`, and with `e = C_d h`,
`‖Ĉ - I‖ ≤ e + (1+e)(C a^{-M} + C #S h^M)`, `‖P̂‖ ≤ (1+e)(C a^{-M} + C #S h^M)`,
`‖N(Ĉ,P̂) - I‖ ≤ e + 2(1+e)(C a^{-M} + C #S h^M)` (`far-H2` with `ε'_n = 0`). -/
theorem far_sparse_unif {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : ℝ} (hM : (d : ℝ) < M)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∃ Cd, 0 ≤ Cd ∧ ∃ h0 > 0, ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a → ∀ S : Finset E,
      (∀ k ∈ S, k ∈ Chd h δ ∧ F h (-k) = F h k ∧ LipAt (F h) (L * h) (r / h) k ∧
        LipAt (F h) (L * h) (r / h) (-k)) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
        (∀ k ∈ S, |Nk (F h) h χ k - twoKappa χ * F h k| ≤ Cd * h * (twoKappa χ * F h k)) ∧
        ‖farC (F h) h χ S - 1‖ ≤ Cd * h + (1 + Cd * h) * (C * a ^ (-M) + C * S.card * h ^ M) ∧
          ‖farP (F h) h χ S‖ ≤ (1 + Cd * h) * (C * a ^ (-M) + C * S.card * h ^ M) ∧
          ‖GaussianLean.realCov (farC (F h) h χ S) (farP (F h) h χ S) - 1‖ ≤
            Cd * h + 2 * ((1 + Cd * h) * (C * a ^ (-M) + C * S.card * h ^ M)) := by
  obtain ⟨C, hC, h1, hh1, hmat⟩ := far_sparse_matrices_unif hβ hCf hc0 hCI hχ hne hδ hδ1 hM
  obtain ⟨Cd, hCd, h2, hh2, hone⟩ := taper_one_lip_unif hβ hCf hc0 hCI hχ hne hδ hδ1 hL hr
  set h3 := 1 / (2 * (Cd + 1))
  have hh3 : 0 < h3 := by positivity
  refine ⟨C, hC, Cd, hCd, min h1 (min h2 h3), lt_min hh1 (lt_min hh2 hh3),
    fun F hF h hh hh0 a ha S hS hdiff hsum => ?_⟩
  have hle1 : h ≤ h1 := hh0.trans (min_le_left _ _)
  have hle2 : h ≤ h2 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ h3 := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he0 : 0 ≤ Cd * h := by positivity
  have he1 : Cd * h < 1 := by
    have : Cd * h ≤ Cd * h3 := mul_le_mul_of_nonneg_left hle3 hCd
    have : Cd * h3 < 1 := by
      simp only [h3]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hdiag : ∀ k ∈ S, |Nk (F h) h χ k - twoKappa χ * F h k| ≤ Cd * h * (twoKappa χ * F h k) ∧
      |Nk (F h) h χ (-k) - twoKappa χ * F h (-k)| ≤ Cd * h * (twoKappa χ * F h (-k)) := fun k hk =>
    ⟨hone F hF h hh hle2 k (hS k hk).1 (hS k hk).2.2.1,
      hone F hF h hh hle2 (-k) (neg_mem_Chd (hS k hk).1) (hS k hk).2.2.2⟩
  obtain ⟨hc, hp⟩ := hmat F hF h hh hle1 a ha (Cd * h) he0 he1 S (fun k hk => (hS k hk).1)
    (fun k hk => (hS k hk).2.1) hdiag hdiff hsum
  refine ⟨fun k hk => (hdiag k hk).1, hc, hp, ?_⟩
  have := (GaussianLean.far_real (farC (F h) h χ S) (farP (F h) h χ S)).1
  have hp0 : 0 ≤ (1 + Cd * h) * (C * a ^ (-M) + C * S.card * h ^ M) := le_trans (norm_nonneg _) hp
  linarith

end GaussianLean.TaperGrid

namespace MLEJets

open MeasureTheory Filter Topology GaussianLean.Skeleton

section ChangeOfNorming

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}

/-- **Change of norming in an expansion** (both directions): with `Dₙ → 1`, `D'ₙ → 1`, `D'ₙDₙ = 1`, `Gₙ → G`,
`Z*ₙ = O_P(1)`: `T*ₙ = GₙZ*ₙ + o_P(1)` iff `DₙT*ₙ = G(D'ₙZ*ₙ) + o_P(1)`. -/
theorem clm_expansion_change {D D' Gs : ℕ → E →L[ℝ] E} {G : E →L[ℝ] E} {Ts Zs : ℕ → Ω → E}
    (hD : Tendsto D atTop (𝓝 1)) (hD' : Tendsto D' atTop (𝓝 1)) (hinv : ∀ n, D' n * D n = 1)
    (hG : Tendsto Gs atTop (𝓝 G)) (hZ : P3OP P Zs) :
    TendstoInMeasure P (fun n ω => Ts n ω - Gs n (Zs n ω)) atTop 0 ↔
      TendstoInMeasure P (fun n ω => D n (Ts n ω) - G (D' n (Zs n ω))) atTop 0 := by
  have hbd : ∀ {A : ℕ → E →L[ℝ] E}, Tendsto A atTop (𝓝 1) → ∀ᶠ n in atTop, ‖A n‖ ≤ ‖(1 : E →L[ℝ] E)‖ + 1 :=
    fun hA => (hA.norm.eventually (gt_mem_nhds (by linarith : ‖(1 : E →L[ℝ] E)‖ < ‖(1 : E →L[ℝ] E)‖ + 1))).mono
      fun n hn => hn.le
  constructor
  · intro hexp
    have h1 := pc_norm_expand hD hG hZ hexp
    have hcoef : Tendsto (fun n => ‖G * (D n - D' n)‖) atTop (𝓝 0) := by
      have : Tendsto (fun n => G * (D n - D' n)) atTop (𝓝 (G * (1 - 1))) :=
        tendsto_const_nhds.mul (hD.sub hD')
      simpa using this.norm
    have h2 := tendstoInMeasure_clm_of_OP (X := Zs) hcoef hZ
    refine (tendstoInMeasure_add_zero h1 h2).congr_left (fun n => ae_of_all _ fun ω => ?_)
    simp [ContinuousLinearMap.mul_def]
  · intro hexp
    have h1 := tendstoInMeasure_clm_of_bdd (by positivity) (hbd hD') hexp
    have hcoef : Tendsto (fun n => ‖D' n * G * D' n - Gs n‖) atTop (𝓝 0) := by
      have : Tendsto (fun n => D' n * G * D' n - Gs n) atTop (𝓝 (1 * G * 1 - G)) :=
        ((hD'.mul tendsto_const_nhds).mul hD').sub hG
      simpa using this.norm
    have h2 := tendstoInMeasure_clm_of_OP (X := Zs) hcoef hZ
    refine (tendstoInMeasure_add_zero h1 h2).congr_left (fun n => ae_of_all _ fun ω => ?_)
    have hT : D' n (D n (Ts n ω)) = Ts n ω := by
      change (D' n * D n) (Ts n ω) = _
      rw [hinv n]; rfl
    simp [ContinuousLinearMap.mul_def, hT]

end ChangeOfNorming

/-- `P3act` is continuous (a linear map between finite-dimensional spaces). -/
lemma continuous_P3act {q : ℕ} : Continuous (P3act (q := q)) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin q)).toLinearEquiv.toLinearMap).continuous_of_finiteDimensional

lemma P3act_mul {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) : P3act (A * B) = P3act A * P3act B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin q)) A B

lemma P3act_one {q : ℕ} : P3act (1 : Matrix (Fin q) (Fin q) ℝ) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin q))

/-- `diag(rₙ) → I` as operators when `rₙ(a) → 1` for every `a`. -/
lemma P3act_diag_tendsto_one {q : ℕ} {r : ℕ → Fin q → ℝ} (hr : ∀ a, Tendsto (fun n => r n a) atTop (𝓝 1)) :
    Tendsto (fun n => P3act (Matrix.diagonal (r n))) atTop (𝓝 1) := by
  have h1 : Tendsto r atTop (𝓝 (fun _ => (1 : ℝ))) := tendsto_pi_nhds.mpr hr
  have h2 := (continuous_P3act.comp (continuous_id.matrix_diagonal)).tendsto _ |>.comp h1
  simpa [Function.comp_def, Matrix.diagonal_one, P3act_one] using h2

/-- **`lem:pc-norm`** (change of norming). Let `J_h = J n`, `J_h(η*) = Js n` be the information matrices (positive
diagonals), `δ_a = J_{aa}^{-1/2}`, `δ*_a = J*_{aa}^{-1/2}`, `Δ = diag(δ)`, `Δ* = diag(δ*)`; `U = T_h - ϑ₀`,
`Z*_h = Zs` the normalised score of the model at `η*` (`O_P(1)`), `Z_h(η*) = ΔΔ*⁻¹Z*_h`, and `Γₙ(η*) = Γs n → Γ`
with `Γ` invertible. If `Δ(J* - J)Δ → 0` and `ΔJΔ → Γ` (`thm:nuislan`(a)), then `δ*_a/δ_a → 1`, `Δ*J*Δ* → Γ`
(`Γ(η*) = Γ`), `Z_h(η*) = Z*_h + o_P(1)`, and
`Δ*⁻¹U = Γₙ(η*)⁻¹Z*_h + o_P(1)` **iff** `Δ⁻¹U = Γ⁻¹Z_h(η*) + o_P(1)`. -/
theorem pc_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
    (J Js Γs : ℕ → Matrix (Fin q) (Fin q) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hJpos : ∀ n a, 0 < J n a a) (hJspos : ∀ n a, 0 < Js n a a)
    (hdiff : Tendsto (fun n => P3norm (fun a => (J n a a) ^ (-(1:ℝ)/2)) (Js n - J n)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => P3norm (fun a => (J n a a) ^ (-(1:ℝ)/2)) (J n)) atTop (𝓝 Γ))
    (hΓs : Tendsto Γs atTop (𝓝 Γ)) (hΓ : IsUnit Γ.det)
    (U Zs : ℕ → Ω → P3Vec q) (hZ : P3OP P Zs) :
    let δ : ℕ → Fin q → ℝ := fun n a => (J n a a) ^ (-(1:ℝ)/2)
    let δs : ℕ → Fin q → ℝ := fun n a => (Js n a a) ^ (-(1:ℝ)/2)
    let Zη : ℕ → Ω → P3Vec q := fun n ω => P3act (Matrix.diagonal (fun a => δ n a / δs n a)) (Zs n ω)
    (∀ a, Tendsto (fun n => δs n a / δ n a) atTop (𝓝 1)) ∧
    Tendsto (fun n => P3norm (δs n) (Js n)) atTop (𝓝 Γ) ∧
    TendstoInMeasure P (fun n ω => Zη n ω - Zs n ω) atTop 0 ∧
    (TendstoInMeasure P (fun n ω => P3act (Matrix.diagonal (fun a => (δs n a)⁻¹)) (U n ω) -
        P3act (Γs n)⁻¹ (Zs n ω)) atTop 0 ↔
      TendstoInMeasure P (fun n ω => P3act (Matrix.diagonal (fun a => (δ n a)⁻¹)) (U n ω) -
        P3act Γ⁻¹ (Zη n ω)) atTop 0) := by
  intro δ δs Zη
  obtain ⟨hr, hΓlim⟩ := P3_norming_change J Js Γ hJpos hJspos hdiff hlim
  have hδpos : ∀ n a, 0 < δ n a := fun n a => Real.rpow_pos_of_pos (hJpos n a) _
  have hδspos : ∀ n a, 0 < δs n a := fun n a => Real.rpow_pos_of_pos (hJspos n a) _
  set D : ℕ → P3Vec q →L[ℝ] P3Vec q := fun n => P3act (Matrix.diagonal (fun a => δs n a / δ n a))
  set D' : ℕ → P3Vec q →L[ℝ] P3Vec q := fun n => P3act (Matrix.diagonal (fun a => δ n a / δs n a))
  have hD : Tendsto D atTop (𝓝 1) := P3act_diag_tendsto_one hr
  have hD' : Tendsto D' atTop (𝓝 1) := by
    refine P3act_diag_tendsto_one fun a => ?_
    have := (hr a).inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr fun n => ?_
    simp only [inv_div]; rfl
  have hinv : ∀ n, D' n * D n = 1 := by
    intro n
    simp only [D, D', ← P3act_mul, Matrix.diagonal_mul_diagonal]
    rw [← P3act_one, ← Matrix.diagonal_one]
    congr 2; funext a
    have := (hδpos n a).ne'; have := (hδspos n a).ne'
    field_simp
  have hG : Tendsto (fun n => P3act (Γs n)⁻¹) atTop (𝓝 (P3act Γ⁻¹)) := by
    have hc : ContinuousAt Inv.inv Γ := by
      refine continuousAt_matrix_inv Γ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hΓ.ne_zero
    exact (continuous_P3act.tendsto _).comp (hc.tendsto.comp hΓs)
  have hDT : ∀ n ω, D n (P3act (Matrix.diagonal (fun a => (δs n a)⁻¹)) (U n ω)) =
      P3act (Matrix.diagonal (fun a => (δ n a)⁻¹)) (U n ω) := by
    intro n ω
    change (D n * P3act (Matrix.diagonal (fun a => (δs n a)⁻¹))) (U n ω) = _
    simp only [D, ← P3act_mul, Matrix.diagonal_mul_diagonal]
    congr 3; funext a
    have := (hδpos n a).ne'; have := (hδspos n a).ne'
    field_simp
  refine ⟨hr, hΓlim, pc_norm_score hD' hZ, ?_⟩
  have key := clm_expansion_change (P := P)
    (Ts := fun n ω => P3act (Matrix.diagonal (fun a => (δs n a)⁻¹)) (U n ω)) hD hD' hinv hG hZ
  simp only [hDT] at key
  exact key

end MLEJets
