import MLEJets.Partials19a
import MLEJets.GridTaper.FoldGridHyp
import GaussianLean.Lattice.FoldLogLip
import GaussianLean.Lattice.GridGeometry

/-!
# `lem:far-sparse` for the folded density `F_h = g_h` of a single `g` of the class `𝒢_h`

`supp/tool_far.tex`, Lemma `lem:far-sparse`. `far_sparse_unif` (`MLEJets.Partials19a`) takes, for the family `F`,
`GridHyp` (hypotheses (i), (iii), (iv) of `sec:taper`), evenness of `F_h` and `LipAt (F_h) (Lh) (r/h)` at `±k`. For
`F_h = g_h`, `g` even with `c(1+|η|_∞)^{-s} ≤ g ≤ C(1+|η|_∞)^{-s}`, `s > d`, differentiable **off the origin** with
`|∇g| ≤ A w₁ g` there (the class `𝒢_h` of the paper with `s = 2b`), these are now derived:

* `GridHyp` from `lem:fold`(1) (`gridHyp_foldE`), evenness from `foldE_neg_of_even`;
* `lipAt_foldE`: `LipAt (g_h) (Lh) (r/h) k` for `k ∈ C_h^δ` with `|k|_∞ ≥ c₁/h`, `2r ≤ c₁`, `r ≤ δπ`,
  `L = (2A/c₁) e^{2Ar/c₁}` (`lem:foldgen` applied to `∇g`, in multiplicative form, `foldSum_le_exp_mul`: the aliases of
  the segment `[k, k+ζ]` avoid the ball of radius `c₁/(2h)`, so non-differentiability of `g` at `0` is harmless);
* `far_sparse_fold`: the conclusions of `far_sparse_unif` for `F_h = g_h` on the band `B_h = {π/(4h) ≤ |k| ≤ π/(2h)}`,
  with `C`, `C_d`, `h₀` depending only on `c, C, s, A`, `χ`, `M` (uniformly over the class with fixed `s`).

What remains of `lem:far-sparse` is the identification of `E X_k X̄_l`, `E X_k X_l` with `Pkl` (`eq:form`), and
uniformity over a range of exponents `s = 2b ∈ [2b₋, 2β₊]` (here `s` is fixed).
-/

noncomputable section
namespace GaussianLean.TaperGrid
open MeasureTheory Set GaussianLean.Taper GaussianLean.Poisson GaussianLean
open Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`LipAt` for the folded density** (`lem:far-sparse`, "`|∇ log g_h| ≤ Ch` on `B'_h`", multiplicative form). -/
theorem lipAt_foldE {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s h δ r c₁ : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hA : 0 ≤ A)
    (hf : ∀ y, y ≠ 0 → HasFDerivAt f (f' y) y) (hf' : ∀ y, y ≠ 0 → ‖f' y‖ ≤ A * wEnv 1 y * f y)
    (hr : 0 ≤ r) (hrδ : r ≤ δ * π) (hc₁ : 0 < c₁) (hrc : 2 * r ≤ c₁)
    {k : E} (hk : k ∈ Chd h δ) (hkn : c₁ / h ≤ ‖WithLp.ofLp k‖) :
    LipAt (foldE h f) (2 * A / c₁ * Real.exp (2 * A * r / c₁) * h) (r / h) k := by
  intro ζ hζ
  set ω : Fin d → ℝ := WithLp.ofLp k
  set z : Fin d → ℝ := WithLp.ofLp ζ
  have hz : ‖z‖ ≤ ‖ζ‖ := MLEJets.PcLower.norm_ofLp_le ζ
  set ρ := c₁ / (2 * h)
  have hρ : 0 < ρ := by positivity
  have hrh : r / h ≤ c₁ / (2 * h) := by
    rw [div_le_div_iff₀ hh (by positivity)]; nlinarith
  -- points `ω + t z`, `t ∈ [-1, 1]` up to the shift, stay in the cell and at norm `≥ ρ`
  have hgood : ∀ y : Fin d → ℝ, ‖y‖ ≤ r / h → (∀ i, |(ω + y) i| ≤ π / h) ∧ ρ ≤ ‖ω + y‖ := by
    intro y hy
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : |ω i| ≤ (1 - δ) * π / h := hk i
      have h2 : |y i| ≤ r / h := (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans hy
      have h3 : r / h ≤ δ * π / h := div_le_div_of_nonneg_right hrδ hh.le
      have : |(ω + y) i| ≤ |ω i| + |y i| := by simpa using abs_add_le (ω i) (y i)
      have e : (1 - δ) * π / h + δ * π / h = π / h := by ring
      linarith
    · have : ‖ω‖ - ‖y‖ ≤ ‖ω + y‖ := by
        have := norm_sub_norm_le ω (-y); simpa [sub_neg_eq_add, norm_neg] using this
      have e : c₁ / h - c₁ / (2 * h) = c₁ / (2 * h) := by field_simp; ring
      linarith
  have hf2 : ∀ y, ρ ≤ ‖y‖ → HasFDerivAt f (f' y) y := fun y hy =>
    hf y (fun h0 => by rw [h0, norm_zero] at hy; linarith)
  have hf2' : ∀ y, ρ ≤ ‖y‖ → ‖f' y‖ ≤ A * wEnv 1 y * f y := fun y hy =>
    hf' y (fun h0 => by rw [h0, norm_zero] at hy; linarith)
  have hzr : ‖z‖ ≤ r / h := hz.trans hζ
  have hts : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • z‖ ≤ r / h := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
      _ ≤ r / h := by linarith
  have hseg : ∀ q : Fin d → ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ ‖ω + t • z + (2 * π / h) • intVec q‖ :=
    fun q t ht => (hgood _ (hts t ht)).2.trans (norm_le_norm_add_alias hh (hgood _ (hts t ht)).1 q)
  have hseg' : ∀ q : Fin d → ℤ, ∀ t ∈ Icc (0 : ℝ) 1,
      ρ ≤ ‖(ω + z) + t • (-z) + (2 * π / h) • intVec q‖ := by
    intro q t ht
    have e : (ω + z) + t • (-z) = ω + (1 - t) • z := by
      rw [sub_smul, one_smul, smul_neg]; abel
    rw [e]; exact hseg q (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have up := foldSum_le_exp_mul hc hlo hhi hs hh hA hρ hf2 hf2' ω z hseg
  have dn := foldSum_le_exp_mul hc hlo hhi hs hh hA hρ hf2 hf2' (ω + z) (-z) hseg'
  rw [add_neg_cancel_right, norm_neg] at dn
  -- the exponent
  set Y := 2 * A / c₁ * h * ‖ζ‖
  have hX : A * (1 + ρ)⁻¹ * ‖z‖ ≤ Y := by
    have h1 : (1 + ρ)⁻¹ ≤ 2 * h / c₁ := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      have : c₁ / (2 * h) = ρ := rfl
      linarith
    calc A * (1 + ρ)⁻¹ * ‖z‖ ≤ A * (2 * h / c₁) * ‖ζ‖ := by gcongr
      _ = Y := by simp only [Y]; ring
  have hY0 : 0 ≤ Y := by positivity
  have hYr : Y ≤ 2 * A * r / c₁ := by
    simp only [Y]
    have : h * ‖ζ‖ ≤ r := by rw [le_div_iff₀ hh] at hζ; linarith
    calc 2 * A / c₁ * h * ‖ζ‖ = 2 * A / c₁ * (h * ‖ζ‖) := by ring
      _ ≤ 2 * A / c₁ * r := by gcongr
      _ = 2 * A * r / c₁ := by ring
  have F0 : 0 < foldSum h f ω := foldSum_pos hc hlo hhi hs hh ω
  set F1 := foldSum h f (ω + z)
  set G := foldSum h f ω
  have hup : F1 ≤ exp Y * G := up.trans (by gcongr)
  have hdn : G ≤ exp Y * F1 := dn.trans (by have := foldSum_pos hc hlo hhi hs hh (ω + z); gcongr)
  have hval : foldE h f (ζ + k) = F1 := by
    simp only [F1, foldE, WithLp.ofLp_add, ω, z, add_comm]
  have hval0 : foldE h f k = G := rfl
  rw [hval, hval0]
  have hE : Y * exp Y ≤ Y * Real.exp (2 * A * r / c₁) := by gcongr
  have heq : 2 * A / c₁ * Real.exp (2 * A * r / c₁) * h * ‖ζ‖ * G = Y * Real.exp (2 * A * r / c₁) * G := by
    simp only [Y]; ring
  rw [heq, abs_le]
  have e1 := exp_sub_one_le_mul_exp Y
  have e2 := one_sub_exp_neg_le Y
  have hYe : Y ≤ Y * exp Y := by
    have := add_one_le_exp Y; nlinarith [exp_pos Y]
  have hG' : Real.exp (-Y) * G ≤ F1 := by
    have := mul_le_mul_of_nonneg_left hdn (exp_pos (-Y)).le
    rwa [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this
  constructor
  · -- `G - F1 ≤ (1 - e^{-Y}) G ≤ Y G`
    nlinarith
  · nlinarith

/-- **`lem:far-sparse` for `F_h = g_h`, uniformly over the class with fixed exponent** (`far_sparse_unif` with its
inputs `GridHyp`, evenness and `LipAt` at `±k` derived): for `c, C, A > 0`, `s > d`, a taper `χ ≢ 0`, `M > d`, there
are `C_*, C_d ≥ 0`, `h₀ > 0` such that for every even `g` with `c(1+|η|_∞)^{-s} ≤ g ≤ C(1+|η|_∞)^{-s}`, measurable,
differentiable off the origin with `|∇g| ≤ A w₁ g` there, every `h ≤ h₀`, `a > 0` and finite `S` in the band
`B_h = {π/(4h) ≤ |k| ≤ π/(2h)}` with the lattice separation of `𝒦_R`: the diagonal relative error is `≤ C_d h` and
`‖N(Ĉ,P̂) - I‖ ≤ C_d h + 2(1 + C_d h)(C_* a^{-M} + C_* #S h^M)` (`far-H2` with `ε'_n = 0`). -/
theorem far_sparse_fold {c C s A : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hs : (d : ℝ) < s) (hA : 0 ≤ A)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ Cs, 0 ≤ Cs ∧ ∃ Cd, 0 ≤ Cd ∧ ∃ h0 > 0, ∀ f : (Fin d → ℝ) → ℝ,
      ∀ f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ,
      (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) → (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) → Measurable f →
      (∀ η, f (-η) = f η) → (∀ y, y ≠ 0 → HasFDerivAt f (f' y) y) →
      (∀ y, y ≠ 0 → ‖f' y‖ ≤ A * wEnv 1 y * f y) →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a → ∀ S : Finset E,
      (∀ k ∈ S, π / (4 * h) ≤ ‖k‖ ∧ ‖k‖ ≤ π / (2 * h)) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
        (∀ k ∈ S, |Nk (foldE h f) h χ k - twoKappa χ * foldE h f k| ≤ Cd * h * (twoKappa χ * foldE h f k)) ∧
        ‖GaussianLean.realCov (farC (foldE h f) h χ S) (farP (foldE h f) h χ S) - 1‖ ≤
            Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * S.card * h ^ M)) := by
  set K := max 1 √d
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  set c₁ := π / (4 * K)
  have hc₁ : 0 < c₁ := by positivity
  set r := min (π / 2) (c₁ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  set L := 2 * A / c₁ * Real.exp (2 * A * r / c₁)
  have hL : 0 ≤ L := by positivity
  have hC : 0 < C := hc.trans_le hcC
  have hCf : 0 < foldOneConst C s d / c := by
    have : C ≤ foldOneConst C s d := by
      unfold foldOneConst
      have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
      have := pi_pos
      have : 0 ≤ C * π ^ (-s) * (1 + π) ^ s * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := by positivity
      linarith
    exact div_pos (hC.trans_le this) hc
  have hCI : 0 ≤ foldOneConst C s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s) :=
    mul_nonneg (foldOneConst_nonneg hC.le) (integral_nonneg fun x => rpow_nonneg (by positivity) _)
  have hβ : 0 ≤ s / 2 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨Cs, hCs, Cd, hCd, h0, hh0, H⟩ := far_sparse_unif hβ hCf (by positivity : 0 < c * (1 + π) ^ (-s)) hCI
    hχ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hM hL hr
  refine ⟨Cs, hCs, Cd, hCd, h0, hh0, fun f f' hlo hhi hmeas heven hf hf' h hh hh0' a ha S hS hdiff hsum => ?_⟩
  have hF := gridHyp_foldE hc hlo hhi hs hmeas
  have hrδ : r ≤ 1 / 2 * π := by have := min_le_left (π / 2) (c₁ / 2); linarith
  have hrc : 2 * r ≤ c₁ := by have := min_le_right (π / 2) (c₁ / 2); linarith
  have hgood : ∀ k ∈ S, k ∈ Chd h (1 / 2) ∧ c₁ / h ≤ ‖WithLp.ofLp k‖ := by
    intro k hk
    obtain ⟨h1, h2⟩ := hS k hk
    refine ⟨fun i => ?_, ?_⟩
    · have := abs_apply_le_norm k i
      have e : π / (2 * h) = (1 - 1 / 2) * π / h := by field_simp; ring
      linarith
    · have hn := norm_le_sqrt_ofLp k
      have e : c₁ / h = π / (4 * h) / K := by simp only [c₁]; field_simp
      rw [e, div_le_iff₀ hK]
      linarith
  have hS' : ∀ k ∈ S, k ∈ Chd h (1 / 2) ∧ (fun h => foldE (d := d) h f) h (-k) = (fun h => foldE h f) h k ∧
      LipAt ((fun h => foldE (d := d) h f) h) (L * h) (r / h) k ∧
      LipAt ((fun h => foldE (d := d) h f) h) (L * h) (r / h) (-k) := by
    intro k hk
    obtain ⟨hkC, hkn⟩ := hgood k hk
    refine ⟨hkC, foldE_neg_of_even heven k, lipAt_foldE hc hlo hhi hs hh hA hf hf' hr.le hrδ hc₁ hrc hkC hkn,
      lipAt_foldE hc hlo hhi hs hh hA hf hf' hr.le hrδ hc₁ hrc (neg_mem_Chd hkC) ?_⟩
    rwa [WithLp.ofLp_neg, norm_neg]
  have := H (fun h => foldE (d := d) h f) hF h hh hh0' a ha S hS' hdiff hsum
  exact ⟨this.1, this.2.2.2⟩

/-- `GridHyp` is monotone in its constants (larger `β`, `C_f`, `C_I`, smaller positive `c₀`). -/
lemma GridHyp.mono {F : ℝ → E → ℝ} {β Cf c0 CI β' Cf' c0' CI' : ℝ} (hF : GridHyp F β Cf c0 CI) (hβ : β ≤ β')
    (hCf : Cf ≤ Cf') (hc0 : 0 < c0') (hc0' : c0' ≤ c0) (hCI : CI ≤ CI') : GridHyp F β' Cf' c0' CI' := by
  have hβ0 := hF.beta_nonneg
  refine ⟨by linarith, fun h hh hh1 => ⟨(hF.ratio h hh hh1).pos, (hF.ratio h hh hh1).meas, by linarith,
    fun ω η => ?_⟩, hc0, fun h hh hh1 ω hω => ?_, fun h hh hh1 => (hF.intC h hh hh1).trans hCI⟩
  · have hr := (hF.ratio h hh hh1).ratio ω η
    have hp := ((hF.ratio h hh hh1).pos η).le
    have h1 : (1 + ‖ω - η‖) ^ (2 * β) ≤ (1 + ‖ω - η‖) ^ (2 * β') :=
      rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (ω - η)]) (by linarith)
    calc F h ω ≤ Cf * (1 + ‖ω - η‖) ^ (2 * β) * F h η := hr
      _ ≤ Cf' * (1 + ‖ω - η‖) ^ (2 * β') * F h η := by
          have := (hF.ratio h hh hh1).one_le_Cf
          have : 0 ≤ Cf' := by linarith
          gcongr
  · have hl := hF.lower h hh hh1 ω hω
    have h1 : h ^ (2 * β') ≤ h ^ (2 * β) := rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    have : 0 ≤ c0 := by linarith
    calc c0' * h ^ (2 * β') ≤ c0 * h ^ (2 * β) := by gcongr
      _ ≤ F h ω := hl

/-- The `lem:fold`(1) constant is bounded over a range of exponents: for `d < s₋ ≤ s ≤ s₊`, `C ≥ 0`,
`C₁(s) ≤ C + C π^{-s₊}(1+π)^{s₊} ∑_q |q|_∞^{-s₋}`. -/
lemma foldOneConst_le_range {C s sm sp : ℝ} (hC : 0 ≤ C) (hsm : (d : ℝ) < sm) (h1 : sm ≤ s) (h2 : s ≤ sp) :
    foldOneConst C s d ≤ C + C * π ^ (-sp) * (1 + π) ^ sp * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := by
  unfold foldOneConst
  have hpi := pi_pos
  have hratio : π ^ (-s) * (1 + π) ^ s ≤ π ^ (-sp) * (1 + π) ^ sp := by
    have e : ∀ t : ℝ, π ^ (-t) * (1 + π) ^ t = ((1 + π) / π) ^ t := fun t => by
      rw [div_rpow (by positivity) hpi.le, rpow_neg hpi.le]; ring
    rw [e, e]
    exact rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hpi]; linarith) h2
  have hsum : ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := by
    refine (summable_norm_intVec_rpow (hsm.trans_le h1)).tsum_le_tsum (fun q => ?_)
      (summable_norm_intVec_rpow hsm)
    rcases eq_or_ne q 0 with rfl | hq
    · have hs0 : 0 < sm := lt_of_le_of_lt (Nat.cast_nonneg d) hsm
      simp [Real.zero_rpow (by linarith : -s ≠ 0), Real.zero_rpow (by linarith : -sm ≠ 0)]
    · exact rpow_le_rpow_of_exponent_le (one_le_norm_intVec hq) (by linarith)
  have hS0 : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  have hr0 : 0 ≤ π ^ (-s) * (1 + π) ^ s := by positivity
  have : C * π ^ (-s) * (1 + π) ^ s * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) ≤
      C * π ^ (-sp) * (1 + π) ^ sp * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := by
    rw [mul_assoc C, mul_assoc C, mul_assoc C, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hratio hsum hS0 (by positivity)) hC
  linarith

/-- **`lem:far-sparse` for `F_h = g_h`, uniformly over the class `𝒢_h`** (exponent `s = 2b` ranging over
`[s₋, s₊]`, `d < s₋`, fixed `c ≤ C`, `A`): as `far_sparse_fold`, with `C_*`, `C_d`, `h₀` depending only on
`c, C, s₋, s₊, A`, `χ`, `M`. -/
theorem far_sparse_fold_range {c C sm sp A : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hsm : (d : ℝ) < sm) (hA : 0 ≤ A)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ Cs, 0 ≤ Cs ∧ ∃ Cd, 0 ≤ Cd ∧ ∃ h0 > 0, ∀ s : ℝ, sm ≤ s → s ≤ sp → ∀ f : (Fin d → ℝ) → ℝ,
      ∀ f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ,
      (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) → (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) → Measurable f →
      (∀ η, f (-η) = f η) → (∀ y, y ≠ 0 → HasFDerivAt f (f' y) y) →
      (∀ y, y ≠ 0 → ‖f' y‖ ≤ A * wEnv 1 y * f y) →
      ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a → ∀ S : Finset E,
      (∀ k ∈ S, π / (4 * h) ≤ ‖k‖ ∧ ‖k‖ ≤ π / (2 * h)) →
      (∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
      (∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q) →
        (∀ k ∈ S, |Nk (foldE h f) h χ k - twoKappa χ * foldE h f k| ≤ Cd * h * (twoKappa χ * foldE h f k)) ∧
        ‖GaussianLean.realCov (farC (foldE h f) h χ S) (farP (foldE h f) h χ S) - 1‖ ≤
            Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * S.card * h ^ M)) := by
  set K := max 1 √d
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  set c₁ := π / (4 * K)
  have hc₁ : 0 < c₁ := by positivity
  set r := min (π / 2) (c₁ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  set L := 2 * A / c₁ * Real.exp (2 * A * r / c₁)
  have hL : 0 ≤ L := by positivity
  have hC : 0 < C := hc.trans_le hcC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set B := C + C * π ^ (-sp) * (1 + π) ^ sp * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm)
  have hCB : C ≤ B := by
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := tsum_nonneg fun q => Real.rpow_nonneg (norm_nonneg _) _
    have := pi_pos
    have : 0 ≤ C * π ^ (-sp) * (1 + π) ^ sp * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-sm) := by positivity
    linarith
  set I := ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-sm)
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
  by_cases hsp : sm ≤ sp
  swap
  · refine ⟨0, le_rfl, 0, le_rfl, 1, one_pos, fun s h1 h2 => absurd (h1.trans h2) hsp⟩
  have hβ' : 0 ≤ sp / 2 := by linarith
  obtain ⟨Cs, hCs, Cd, hCd, h0, hh0, H⟩ := far_sparse_unif hβ' (div_pos (hC.trans_le hCB) hc)
    (by positivity : 0 < c * (1 + π) ^ (-sp)) (mul_nonneg (hC.le.trans hCB) hI0)
    hχ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hM hL hr
  refine ⟨Cs, hCs, Cd, hCd, h0, hh0,
    fun s hs1 hs2 f f' hlo hhi hmeas heven hf hf' h hh hh0' a ha S hS hdiff hsum => ?_⟩
  have hs : (d : ℝ) < s := hsm.trans_le hs1
  have hB := foldOneConst_le_range hC.le hsm hs1 hs2
  have hInt : ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s) ≤ I := by
    refine integral_mono (integrable_one_add_norm (by simpa using hs)) (integrable_one_add_norm (by simpa using hsm))
      (fun x => rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith))
  have hF := (gridHyp_foldE hc hlo hhi hs hmeas).mono (β' := sp / 2) (Cf' := B / c) (c0' := c * (1 + π) ^ (-sp))
    (CI' := B * I) (by linarith) (div_le_div_of_nonneg_right hB hc.le) (by positivity)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith [pi_pos]) (by linarith)) hc.le)
    (mul_le_mul hB hInt (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _) (hC.le.trans hCB))
  have hrδ : r ≤ 1 / 2 * π := by have := min_le_left (π / 2) (c₁ / 2); linarith
  have hrc : 2 * r ≤ c₁ := by have := min_le_right (π / 2) (c₁ / 2); linarith
  have hgood : ∀ k ∈ S, k ∈ Chd h (1 / 2) ∧ c₁ / h ≤ ‖WithLp.ofLp k‖ := by
    intro k hk
    obtain ⟨h1, h2⟩ := hS k hk
    refine ⟨fun i => ?_, ?_⟩
    · have := abs_apply_le_norm k i
      have e : π / (2 * h) = (1 - 1 / 2) * π / h := by field_simp; ring
      linarith
    · have hn := norm_le_sqrt_ofLp k
      have e : c₁ / h = π / (4 * h) / K := by simp only [c₁]; field_simp
      rw [e, div_le_iff₀ hK]
      linarith
  have hS' : ∀ k ∈ S, k ∈ Chd h (1 / 2) ∧ (fun h => foldE (d := d) h f) h (-k) = (fun h => foldE h f) h k ∧
      LipAt ((fun h => foldE (d := d) h f) h) (L * h) (r / h) k ∧
      LipAt ((fun h => foldE (d := d) h f) h) (L * h) (r / h) (-k) := by
    intro k hk
    obtain ⟨hkC, hkn⟩ := hgood k hk
    refine ⟨hkC, foldE_neg_of_even heven k, lipAt_foldE hc hlo hhi hs hh hA hf hf' hr.le hrδ hc₁ hrc hkC hkn,
      lipAt_foldE hc hlo hhi hs hh hA hf hf' hr.le hrδ hc₁ hrc (neg_mem_Chd hkC) ?_⟩
    rwa [WithLp.ofLp_neg, norm_neg]
  have := H (fun h => foldE (d := d) h f) hF h hh hh0' a ha S hS' hdiff hsum
  exact ⟨this.1, this.2.2.2⟩

end GaussianLean.TaperGrid
