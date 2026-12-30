import MLEJets.GridTaper.CompanionSymmJ
/-!
# Companion `thm:grid`(a), `J ≥ 1`: the smoothing lemma on the grid, signed form
(companion paper: `appendix.tex`, Section `app:grid`, "Regressors and remainder": "By Lemma `lem:alias` and the
smoothing lemma, uniformly in `K₀ ≤ |k| ≤ cπ/h`, `B^h_j(k) = ‖χ̂‖² ∑_{i ≥ j} T_{ji}{…}`")

The first-order smoothing lemma for a signed symbol `g` of order `s > d` on the grid:
`B^h_g(k) = (2π)^d‖χ‖² g_h(k) + o(|k|^{-s})`, uniformly in `h` and `k ∈ 𝒦_N`, where `g_h` is the folded symbol.
`g` need not be positive: it is written as `P - 2A w` with `w = (1+|·|_∞)^{-s}` and `P = g + 2Aw ≍ w`, and
`lem:taper`(1) (`taper_one`) is applied to the two positive densities.

* `gridB_add_smul`: `B_{f + a g} = B_f + a B_g`;
* `bracket_slow`: `(1+|y|)^{-s} = (1+|x|)^{-s}(1 + o(1))` for `|y - x| ≤ R`, `|x| → ∞`;
* **`gridB_smooth`**: the signed smoothing lemma.
-/

open MeasureTheory Filter GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson Metric
open scoped Real Topology RealInnerProductSpace

noncomputable section

namespace Microergodic.CompanionLoc

variable {d : ℕ}

/-- `B_{f + a g} = B_f + a B_g`. -/
lemma gridB_add_smul {n : ℕ} {f g : Freq d → ℝ} (hf : Integrable f) (hg : Integrable g) (a : ℝ)
    (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    gridB (fun ω => f ω + a * g ω) χ h t k = gridB f χ h t k + a * gridB g χ h t k := by
  have hS : ∀ i j, gridCov (fun ω => f ω + a * g ω) t i j = gridCov f t i j + a * gridCov g t i j := by
    intro i j
    simp only [gridCov, specCov]
    rw [← integral_const_mul, ← integral_add (integrable_mul_cos hf _) ((integrable_mul_cos hg _).const_mul a)]
    congr 1; funext ω; ring
  unfold gridB coefCov
  simp_rw [hS]
  have e : ∀ x y : ℂ, ∀ u v : ℝ, x * y * (((u + a * v : ℝ)) : ℂ) = x * y * (u : ℂ) + (a : ℂ) * (x * y * (v : ℂ)) := by
    intro x y u v; push_cast; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.re_ofReal_mul]

/-- **Slow variation of the bracket**: `|(1+|y|)^{-s} - (1+|x|)^{-s}| ≤ ε(1+|x|)^{-s}` for `|y - x| ≤ R`,
`|x| ≥ ρ(R, ε)`. -/
lemma bracket_slow {V : Type*} [SeminormedAddCommGroup V] (s : ℝ) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ x y : V, ρ ≤ ‖x‖ → ‖y - x‖ ≤ R →
      |(1 + ‖y‖) ^ (-s) - (1 + ‖x‖) ^ (-s)| ≤ ε * (1 + ‖x‖) ^ (-s) := by
  have hct : ContinuousAt (fun t : ℝ => t ^ (-s)) 1 :=
    Real.continuousAt_rpow_const 1 (-s) (Or.inl one_ne_zero)
  obtain ⟨δ1, hδ1, ht⟩ := Metric.continuousAt_iff.1 hct ε hε
  refine ⟨R / δ1, fun x y hx hxy => ?_⟩
  set a := 1 + ‖x‖
  set b := 1 + ‖y‖
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : |b - a| ≤ R := by
    have := abs_norm_sub_norm_le y x
    simp only [a, b]; rw [show 1 + ‖y‖ - (1 + ‖x‖) = ‖y‖ - ‖x‖ by ring]; linarith
  set t := b / a
  have ht0 : 0 < t := div_pos hb ha
  have htd : dist t 1 < δ1 := by
    rw [Real.dist_eq]
    have : t - 1 = (b - a) / a := by simp only [t]; field_simp
    rw [this, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    have h1 : R / δ1 < a := by simp only [a]; linarith
    rw [div_lt_iff₀ hδ1] at h1
    calc |b - a| ≤ R := hab
      _ < a * δ1 := by linarith
      _ = δ1 * a := by ring
  have hB := ht htd
  rw [Real.dist_eq, Real.one_rpow] at hB
  have hbt : b = t * a := by simp only [t]; field_simp
  have hpow : b ^ (-s) = t ^ (-s) * a ^ (-s) := by rw [hbt, Real.mul_rpow ht0.le ha.le]
  rw [hpow, show t ^ (-s) * a ^ (-s) - a ^ (-s) = (t ^ (-s) - 1) * a ^ (-s) by ring, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  exact mul_le_mul_of_nonneg_right hB.le (Real.rpow_nonneg ha.le _)

/-- The comparison density `w(ω) = (1+|ω|_∞)^{-s}` on `ℝ^d`. -/
def wE (s : ℝ) : Freq d → ℝ := fun ω => (1 + ‖WithLp.ofLp ω‖) ^ (-s)

lemma wE_le (s : ℝ) (hs : 0 ≤ s) (ω : Freq d) : wE s ω ≤ (1 + d) ^ s * (1 + ‖ω‖) ^ (-s) := by
  unfold wE
  have h1 : ‖ω‖ ≤ (1 + d) * ‖WithLp.ofLp ω‖ := by
    have := norm_toLp_le (WithLp.ofLp ω); simpa using this
  have h2 : (1 + ‖ω‖) ≤ (1 + d) * (1 + ‖WithLp.ofLp ω‖) := by
    nlinarith [norm_nonneg (WithLp.ofLp ω), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h3 : ((1 + d) * (1 + ‖WithLp.ofLp ω‖)) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + d)] at h3
  have hp : 0 < (1 + (d : ℝ)) ^ s := by positivity
  have hp' : ((1 + (d : ℝ)) ^ s) * ((1 + (d : ℝ)) ^ s)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  calc (1 + ‖WithLp.ofLp ω‖) ^ (-s) = ((1 : ℝ) + d) ^ s * ((((1 : ℝ) + d) ^ s)⁻¹ * (1 + ‖WithLp.ofLp ω‖) ^ (-s)) := by
        rw [← mul_assoc, hp', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hp.le

lemma wE_meas (s : ℝ) : Measurable (wE (d := d) s) := by
  unfold wE
  exact (((PiLp.continuous_ofLp 2 _).norm.const_add 1).rpow_const fun _ => Or.inl (by positivity)).measurable

lemma wE_int {s : ℝ} (hs : (d : ℝ) < s) : Integrable (wE (d := d) s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  refine ((integrable_bracket hs).const_mul ((1 + d) ^ s)).mono' (wE_meas s).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by unfold wE; positivity)]
  exact wE_le s hs0 ω

lemma wE_even (s : ℝ) (ω : Freq d) : wE s (-ω) = wE s ω := by
  simp [wE]

lemma gE_wE (s : ℝ) (η : Fin d → ℝ) : gE (wE s) η = (1 + ‖η‖) ^ (-s) := by
  simp [gE, fsym, wE]

lemma gE_of_even {g : Freq d → ℝ} (hg : ∀ ω, g (-ω) = g ω) (η : Fin d → ℝ) : gE g η = g (WithLp.toLp 2 η) := by
  simp [gE, fsym, hg]

end Microergodic.CompanionLoc

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

omit M in
lemma gridB_eq_Nk {g : Freq d → ℝ} (hgi : Integrable g) {N : ℕ} (hh : 0 < D.h N) (hinj : Function.Injective (D.pts N))
    (hχ : ∀ q, q ∉ Set.range (D.pts N) → D.χ (D.h N • zE q) = 0) (hg : FoldDens (D.h N) (gE g)) (k : Freq d) :
    gridB g D.χ (D.h N) (D.t N) k = Nk (foldE (D.h N) (gE g)) (D.h N) D.χ k :=
  coefVar_eq_Nk (χ := D.χ) hgi hh hinj hχ hg k

/-- **The signed smoothing lemma on the grid**: for an even measurable symbol `g` with `|g| ≤ A(1+|ω|)^{-s}`,
`s > d`, which varies slowly at its order (`|g(ω+ζ) - g(ω)| ≤ ε(1+|ω|)^{-s}` for `|ζ| ≤ R`, `|ω| ≥ ρ(R,ε)`),
`|B^h_g(k) - (2π)^d‖χ‖² g_h(k)| ≤ η|k|^{-s}` for `h_N ≤ h₁`, `k ∈ 𝒦_N`, `|k| ≥ ρ`. -/
theorem gridB_smooth {g : Freq d → ℝ} {s A : ℝ} (hs : (d : ℝ) < s) (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) (hgb : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s))
    (hslow : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      |g (ω + ζ) - g ω| ≤ ε * (1 + ‖ω‖) ^ (-s)) :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N, ρ ≤ ‖freqPt D.L k‖ →
      |gridB g D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (gE g) (freqPt D.L k)| ≤ η * ‖freqPt D.L k‖ ^ (-s) := by
  intro η hη
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set A' := max A 1 with hA'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hA'0 : 0 < A' := by linarith
  set W : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-s) with hW
  have hW0 : ∀ y, 0 ≤ W y := fun y => by positivity
  -- the bound of `g` in coordinates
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
  -- local slow variation of the two folded densities
  have hWslow : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ y : Fin d → ℝ, ρ ≤ ‖(WithLp.toLp 2 y : Freq d)‖ →
      ∀ ζ : Freq d, ‖ζ‖ ≤ R → |W (y + WithLp.ofLp ζ) - W y| ≤ ε * W y := by
    intro R hR ε hε
    obtain ⟨ρ, hρ⟩ := bracket_slow (V := Fin d → ℝ) s hR hε
    refine ⟨(1 + d) * |ρ|, fun y hy ζ hζ => ?_⟩
    have hy' : ρ ≤ ‖y‖ := by
      have := norm_toLp_le y
      have : (1 + d) * |ρ| ≤ (1 + d) * ‖y‖ := hy.trans this
      have := le_of_mul_le_mul_left this (by positivity)
      exact (le_abs_self ρ).trans this
    have hz : ‖y + WithLp.ofLp ζ - y‖ ≤ R := by
      rw [add_sub_cancel_left]
      exact (by simpa using MLEJets.PcLower.norm_ofLp_le ζ : ‖WithLp.ofLp ζ‖ ≤ ‖ζ‖).trans hζ
    exact hρ y _ hy' hz
  have hPslow : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ y : Fin d → ℝ, ρ ≤ ‖(WithLp.toLp 2 y : Freq d)‖ →
      ∀ ζ : Freq d, ‖ζ‖ ≤ R → |gE P (y + WithLp.ofLp ζ) - gE P y| ≤ ε * gE P y := by
    intro R hR ε hε
    obtain ⟨ρ1, h1⟩ := hslow R hR (A' * ε / 2) (by positivity)
    obtain ⟨ρ2, h2⟩ := hWslow R hR (ε / 4) (by positivity)
    refine ⟨max ρ1 ρ2, fun y hy ζ hζ => ?_⟩
    have a1 := h1 (WithLp.toLp 2 y) ζ ((le_max_left _ _).trans hy) hζ
    have a2 := h2 y ((le_max_right _ _).trans hy) ζ hζ
    have e1 : WithLp.toLp 2 (y + WithLp.ofLp ζ) = WithLp.toLp 2 y + ζ := by
      rw [WithLp.toLp_add, WithLp.toLp_ofLp]
    have hb : (1 + ‖(WithLp.toLp 2 y : Freq d)‖) ^ (-s) ≤ W y :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toLp (ι := Fin d) y]) (by linarith)
    rw [hPE, hPE, hgE, hgE, e1]
    have hlo := hPlo y
    have hWy : 0 ≤ W y := hW0 y
    calc |g (WithLp.toLp 2 y + ζ) + 2 * A' * W (y + WithLp.ofLp ζ) - (g (WithLp.toLp 2 y) + 2 * A' * W y)|
        ≤ |g (WithLp.toLp 2 y + ζ) - g (WithLp.toLp 2 y)| + 2 * A' * |W (y + WithLp.ofLp ζ) - W y| := by
          rw [show g (WithLp.toLp 2 y + ζ) + 2 * A' * W (y + WithLp.ofLp ζ) - (g (WithLp.toLp 2 y) + 2 * A' * W y) =
            (g (WithLp.toLp 2 y + ζ) - g (WithLp.toLp 2 y)) + 2 * A' * (W (y + WithLp.ofLp ζ) - W y) by ring]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A')]
      _ ≤ A' * ε / 2 * W y + 2 * A' * (ε / 4 * W y) := by
          gcongr
          exact a1.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = ε * (A' * W y) := by ring
      _ ≤ ε * (g (WithLp.toLp 2 y) + 2 * A' * W y) := by
          rw [hPE, hgE] at hlo
          exact mul_le_mul_of_nonneg_left hlo hε.le
  have hsumP : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ y, Summable fun q : Fin d → ℤ => gE P (y + (2 * π / h) • intVec q) :=
    fun h hh _ y => summable_fold_of_le hh hs (fun η => le_trans (by positivity) (hPlo η)) hPhi y
  have hsumW : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ y,
      Summable fun q : Fin d → ℤ => gE (wE (d := d) s) (y + (2 * π / h) • intVec q) :=
    fun h hh _ y => summable_fold_of_le hh hs (fun η => le_trans (by positivity) (hWlo η)) hWhi y
  have hLP := locSlow_foldE_of_slow hsumP hPslow (δ := 1 - D.c) (by linarith)
  have hLW := locSlow_foldE_of_slow hsumW (fun R hR ε hε => by
    obtain ⟨ρ, hρ⟩ := hWslow R hR ε hε
    exact ⟨ρ, fun y hy ζ hζ => by rw [gE_wE, gE_wE]; exact hρ y hy ζ hζ⟩) (δ := 1 - D.c) (by linarith)
  -- the constants
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2) with hcχ
  have hcχ0 : 0 ≤ cχ := by positivity
  set K1 := foldOneConst (3 * A') s d
  set K2 := foldOneConst 1 s d
  have hK1 : 0 ≤ K1 := foldOneConst_nonneg (by positivity)
  have hK2 : 0 ≤ K2 := foldOneConst_nonneg zero_le_one
  set Z := cχ * (K1 + 2 * A' * K2) * (1 + d) ^ s + 1 with hZ
  have hZ0 : 0 < Z := by positivity
  set η' := η / Z
  have hη' : 0 < η' := div_pos hη hZ0
  obtain ⟨ρ1, h01, hh01, H1⟩ := taper_one hFP hLP M.isTaper (GridModelPaper.chi_ne M)
    (by linarith : 0 < 1 - D.c) (by linarith) η' hη'
  obtain ⟨ρ2, h02, hh02, H2⟩ := taper_one hFW hLW M.isTaper (GridModelPaper.chi_ne M)
    (by linarith : 0 < 1 - D.c) (by linarith) η' hη'
  refine ⟨max ρ1 ρ2, min (min h01 h02) 1, by positivity, fun N hN k hk hkρ => ?_⟩
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_right _ _)
  have hhP : D.h N ≤ h01 := hN.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhW : D.h N ≤ h02 := hN.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hkC := M.mem_Chd hk
  have A1 := H1 (D.h N) hh hhP _ hkC ((le_max_left _ _).trans hkρ)
  have A2 := H2 (D.h N) hh hhW _ hkC ((le_max_right _ _).trans hkρ)
  rw [← hcχ] at A1 A2
  -- the variances as `N_k`
  have hfdP : FoldDens (D.h N) (gE P) := MLEJets.FarGrid.foldDens_of_bounds hA'0 hPlo hPhi hs hPEm
    (fun y => by rw [gE_of_even hPe, gE_of_even hPe, WithLp.toLp_neg, hPe]) hh hh1
  have hfdW : FoldDens (D.h N) (gE (wE (d := d) s)) := MLEJets.FarGrid.foldDens_of_bounds one_pos hWlo hWhi hs hWEm
    (fun y => by rw [gE_wE, gE_wE, norm_neg]) hh hh1
  have eP := gridB_eq_Nk hPi hh (M.design.pts_inj N) (M.chi_off N) hfdP (freqPt D.L k)
  have eW := gridB_eq_Nk hwi hh (M.design.pts_inj N) (M.chi_off N) hfdW (freqPt D.L k)
  have eB := gridB_add_smul hgi hwi (2 * A') D.χ (D.h N) (D.t N) (freqPt D.L k)
  -- the folded densities
  set y := WithLp.ofLp (freqPt D.L k)
  have hsg : Summable fun q : Fin d → ℤ => gE g (y + (2 * π / D.h N) • intVec q) := by
    have h1 := hsumP (D.h N) hh hh1 y
    have h2 := (hsumW (D.h N) hh hh1 y).mul_left (2 * A')
    refine (h1.sub h2).congr fun q => ?_
    rw [hPE, gE_wE]; simp only [hW]; ring
  have eF : foldE (D.h N) (gE P) (freqPt D.L k) =
      foldE (D.h N) (gE g) (freqPt D.L k) + 2 * A' * foldE (D.h N) (gE (wE (d := d) s)) (freqPt D.L k) := by
    simp only [foldE, foldSum]
    rw [← tsum_mul_left, ← hsg.tsum_add ((hsumW (D.h N) hh hh1 y).mul_left (2 * A'))]
    congr 1; funext q; rw [hPE, gE_wE]
  -- the folded envelope at `k`
  have hyk : ‖y‖ ≤ π / D.h N := by
    have h1 : ‖y‖ ≤ ‖freqPt D.L k‖ := by simpa using MLEJets.PcLower.norm_ofLp_le (freqPt D.L k)
    have h2 := M.norm_freq_le hk
    have h3 : D.c * π / D.h N ≤ π / D.h N := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hh.le
    linarith
  have hm : mEnv (D.h N) s y = (1 + ‖y‖) ^ (-s) := mEnv_eq_wEnv hh hyk
  have hmk : (1 + ‖y‖) ^ (-s) ≤ (1 + d) ^ s * ‖freqPt D.L k‖ ^ (-s) := by
    have := wE_le s hs0 (freqPt D.L k)
    have hk0 := M.norm_freq_pos hk
    refine this.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith)) (by positivity))
  have FP := (fold_one hA'0 hPlo hPhi hs hh hh1 y).2
  have FW := (fold_one one_pos hWlo hWhi hs hh hh1 y).2
  have FP0 : 0 ≤ foldE (D.h N) (gE P) (freqPt D.L k) :=
    le_trans (mul_nonneg hA'0.le (mEnv_nonneg _ _ _)) (fold_one hA'0 hPlo hPhi hs hh hh1 y).1
  have FW0 : 0 ≤ foldE (D.h N) (gE (wE (d := d) s)) (freqPt D.L k) :=
    le_trans (mul_nonneg zero_le_one (mEnv_nonneg _ _ _)) (fold_one one_pos hWlo hWhi hs hh hh1 y).1
  change foldSum (D.h N) (gE P) y ≤ K1 * mEnv (D.h N) s y at FP
  change foldSum (D.h N) (gE (wE (d := d) s)) y ≤ K2 * mEnv (D.h N) s y at FW
  rw [hm] at FP FW
  have FP' : foldE (D.h N) (gE P) (freqPt D.L k) ≤ K1 * (1 + ‖y‖) ^ (-s) := FP
  have FW' : foldE (D.h N) (gE (wE (d := d) s)) (freqPt D.L k) ≤ K2 * (1 + ‖y‖) ^ (-s) := FW
  -- assemble
  have hBg : gridB g D.χ (D.h N) (D.t N) (freqPt D.L k) =
      gridB P D.χ (D.h N) (D.t N) (freqPt D.L k) - 2 * A' * gridB (wE s) D.χ (D.h N) (D.t N) (freqPt D.L k) := by
    rw [show P = fun ω => g ω + 2 * A' * wE s ω from rfl, eB]; ring
  have hfg : foldE (D.h N) (gE g) (freqPt D.L k) =
      foldE (D.h N) (gE P) (freqPt D.L k) - 2 * A' * foldE (D.h N) (gE (wE (d := d) s)) (freqPt D.L k) := by
    rw [eF]; ring
  rw [hBg, hfg, eP, eW]
  set FPk := foldE (D.h N) (gE P) (freqPt D.L k)
  set FWk := foldE (D.h N) (gE (wE (d := d) s)) (freqPt D.L k)
  have hy0 : 0 ≤ (1 + ‖y‖) ^ (-s) := by positivity
  calc |Nk (foldE (D.h N) (gE P)) (D.h N) D.χ (freqPt D.L k) -
          2 * A' * Nk (foldE (D.h N) (gE (wE s))) (D.h N) D.χ (freqPt D.L k) - cχ * (FPk - 2 * A' * FWk)|
      = |(Nk (foldE (D.h N) (gE P)) (D.h N) D.χ (freqPt D.L k) - cχ * FPk) -
          2 * A' * (Nk (foldE (D.h N) (gE (wE s))) (D.h N) D.χ (freqPt D.L k) - cχ * FWk)| := by ring_nf
    _ ≤ η' * (cχ * FPk) + 2 * A' * (η' * (cχ * FWk)) := by
        refine (abs_sub _ _).trans (add_le_add A1 ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A')]
        exact mul_le_mul_of_nonneg_left A2 (by positivity)
    _ = η' * cχ * (FPk + 2 * A' * FWk) := by ring
    _ ≤ η' * cχ * ((K1 + 2 * A' * K2) * ((1 + d) ^ s * ‖freqPt D.L k‖ ^ (-s))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : FPk + 2 * A' * FWk ≤ (K1 + 2 * A' * K2) * (1 + ‖y‖) ^ (-s) := by nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hmk (by positivity))
    _ = η' * (cχ * (K1 + 2 * A' * K2) * (1 + d) ^ s) * ‖freqPt D.L k‖ ^ (-s) := by ring
    _ ≤ η' * Z * ‖freqPt D.L k‖ ^ (-s) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη'.le) (by positivity)
    _ = η * ‖freqPt D.L k‖ ^ (-s) := by simp only [η']; field_simp

/-! ### The folded basis functions -/

omit M in
/-- Homogeneity of the jet terms: `p(h⁻¹y) = h^s p(y)`. -/
lemma jetTerm_inv_smul {e' : Freq d → ℝ} (s : ℝ) {h : ℝ} (hh : 0 < h) (y : Freq d) :
    jetTerm e' s (h⁻¹ • y) = h ^ s * jetTerm e' s y := by
  unfold jetTerm
  have hn : ‖h⁻¹ • y‖ = h⁻¹ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  have hdir : ‖h⁻¹ • y‖⁻¹ • (h⁻¹ • y) = ‖y‖⁻¹ • y := by
    rw [hn, smul_smul, mul_inv, inv_inv, mul_assoc, mul_comm ‖y‖⁻¹ h⁻¹, ← mul_assoc, mul_inv_cancel₀ hh.ne',
      one_mul]
  rw [hdir, hn, Real.mul_rpow (inv_nonneg.2 hh.le) (norm_nonneg _), Real.inv_rpow hh.le, Real.rpow_neg hh.le,
    inv_inv]
  ring

omit M in
lemma toLp_fold (h : ℝ) (k : Freq d) (q : Fin d → ℤ) :
    (WithLp.toLp 2 (WithLp.ofLp k + (2 * π / h) • intVec q) : Freq d) = k + latticePt d (2 * π / h) q := by
  ext i; simp [latticePt, intVec]

omit M in
lemma rpow_le_two_rpow_bracket {x s : ℝ} (hx : 1 ≤ x) (hs : 0 ≤ s) : x ^ (-s) ≤ 2 ^ s * (1 + x) ^ (-s) := by
  have h1 : (2 * x) ^ (-s) ≤ (1 + x) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  calc x ^ (-s) = 2 ^ s * ((2 ^ s)⁻¹ * x ^ (-s)) := by rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2.le

omit M in
lemma exists_rpow_neg_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ ρ ≥ 1, ∀ x, ρ ≤ x → x ^ (-δ) ≤ ε := by
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds hε))
  exact ⟨max ρ 1, le_max_right _ _, fun x hx => hρ x ((le_max_left _ _).trans hx)⟩

/-- **The basis functions are their leading jet up to a smaller order**:
`|b_j(ω) - e_j(ω̂)|ω|^{-2β-γ_j}| ≤ C|ω|^{-2β-γ_j-δ}` for `|ω| ≥ 1` (Assumption `ass:C`: `T` is unit upper
triangular, `γ_i > γ_j` for `i > j`, and `γ_{J+1} > γ_j`). -/
theorem b_sub_jet (j : Fin (J + 1)) : ∃ δ > 0, ∃ C ≥ 0, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    |D.b j ω - jetTerm (e j) (2 * β + γ j) ω| ≤ C * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
  classical
  obtain ⟨T, C, hTd, hTlow, hexp⟩ := M.basis.expansion
  obtain ⟨E, hE⟩ := M.e_bdd
  obtain ⟨δ1, hδ1, hδ1i⟩ : ∃ δ > 0, ∀ i, j < i → γ j + δ ≤ γ i := by
    by_cases hS : (Finset.univ.filter (fun i => j < i)).Nonempty
    · refine ⟨(Finset.univ.filter (fun i => j < i)).inf' hS (fun i => γ i - γ j), ?_, fun i hi => ?_⟩
      · show 0 < _
        rw [Finset.lt_inf'_iff]; intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        linarith [M.gamma_mono hi]
      · have := Finset.inf'_le (fun i => γ i - γ j) (by simp [hi] : i ∈ Finset.univ.filter (fun i => j < i))
        linarith
    · exact ⟨1, one_pos, fun i hi => (hS ⟨i, by simp [hi]⟩).elim⟩
  have hR : γ j < γR := by linarith [M.gamma_le j, M.gammaR]
  set δ := min δ1 (γR - γ j)
  have hδ : 0 < δ := lt_min hδ1 (by linarith)
  refine ⟨δ, hδ, |C| + ∑ i, |T j i| * |E|, by positivity, fun ω hω => ?_⟩
  have h0 : 0 < ‖ω‖ := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 h0)
  have hrem := hexp j 0 (by norm_num) ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at hrem
  set P : Fin (J + 1) → ℝ := fun i => T j i * jetTerm (e i) (2 * β + γ i) ω
  have hsplit : ∀ i, P i = (if i = j then jetTerm (e j) (2 * β + γ j) ω else 0) + (if i = j then 0 else P i) := by
    intro i; split_ifs with h
    · subst h; simp only [P, hTd]; ring
    · ring
  have hsum : ∑ i, P i = jetTerm (e j) (2 * β + γ j) ω + ∑ i, (if i = j then 0 else P i) := by
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
      ite_eq_left (Finset.mem_univ _)]
  have hX : 0 ≤ ‖ω‖ ^ (-(2 * β + γ j) - δ) := Real.rpow_nonneg h0.le _
  have hoff : |∑ i, (if i = j then 0 else P i)| ≤ (∑ i, |T j i| * |E|) * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs with hij
    · simp only [abs_zero]; positivity
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [P, hTlow i j hlt, zero_mul, abs_zero]; positivity
    simp only [P, jetTerm]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((hE i _ hsph).trans (le_abs_self _))
      (Real.rpow_le_rpow_of_exponent_le hω ?_) (Real.rpow_nonneg h0.le _) (abs_nonneg _)) (abs_nonneg _)
    have := hδ1i i hgt
    have : δ ≤ δ1 := min_le_left _ _
    linarith
  have hr2 : |C| * ‖ω‖ ^ (-(2 * β + γR)) ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hω ?_) (abs_nonneg _)
    have : δ ≤ γR - γ j := min_le_right _ _
    linarith
  have e1 : D.b j ω - jetTerm (e j) (2 * β + γ j) ω =
      (D.b j ω - ∑ i, P i) + ∑ i, (if i = j then 0 else P i) := by rw [hsum]; ring
  rw [e1]
  calc _ ≤ |D.b j ω - ∑ i, P i| + |∑ i, (if i = j then 0 else P i)| := abs_add_le _ _
    _ ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j) - δ) + (∑ i, |T j i| * |E|) * ‖ω‖ ^ (-(2 * β + γ j) - δ) := by
        refine add_le_add (le_trans ?_ hr2) hoff
        exact hrem.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg h0.le _))
    _ = _ := by ring

/-- **Slow variation of `b_j` at its order**: `|b_j(ω+ζ) - b_j(ω)| ≤ ε(1+|ω|)^{-2β-γ_j}` for `|ζ| ≤ R`,
`|ω| ≥ ρ(R,ε)`. -/
theorem b_slow (j : Fin (J + 1)) : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
    |D.b j (ω + ζ) - D.b j ω| ≤ ε * (1 + ‖ω‖) ^ (-(2 * β + γ j)) := by
  intro R hR ε hε
  set s := 2 * β + γ j
  have hs : 0 ≤ s := by linarith [M.beta_nonneg, M.gamma_nonneg j]
  obtain ⟨δ, hδ, Cr, hCr, hr⟩ := M.b_sub_jet j
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  obtain ⟨ρ0, hρ0, hj⟩ := jet_slow (M.basis.e_cont j) s hR (by positivity : 0 < ε / (2 * 2 ^ s))
  set K := Cr * (2 ^ (s + δ) + 1)
  have hK : 0 ≤ K := by positivity
  obtain ⟨ρ1, hρ1, hsm⟩ := exists_rpow_neg_le hδ (by positivity : 0 < ε / (2 * 2 ^ s * (K + 1)))
  refine ⟨max (max ρ0 ρ1) (2 * R + 2), fun ω ζ hω hζ => ?_⟩
  have hω0 : ρ0 ≤ ‖ω‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hω)
  have hω1 : ρ1 ≤ ‖ω‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hω)
  have hω2 : 2 * R + 2 ≤ ‖ω‖ := (le_max_right _ _).trans hω
  have hn1 : 1 ≤ ‖ω‖ := by linarith
  have hn0 : 0 < ‖ω‖ := by linarith
  have hωζ : ‖ω‖ / 2 ≤ ‖ω + ζ‖ := by
    have := norm_sub_norm_le ω (-ζ); rw [sub_neg_eq_add, norm_neg] at this; linarith
  have hωζ1 : 1 ≤ ‖ω + ζ‖ := by linarith
  have a1 := hj ω ζ hω0 hζ
  have a2 := hr (ω + ζ) hωζ1
  have a3 := hr ω hn1
  have hp : ‖ω + ζ‖ ^ (-s - δ) ≤ 2 ^ (s + δ) * ‖ω‖ ^ (-s - δ) := by
    have h1 : ‖ω + ζ‖ ^ (-s - δ) ≤ (‖ω‖ / 2) ^ (-s - δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hωζ (by linarith)
    rw [Real.div_rpow hn0.le (by norm_num), show -s - δ = -(s + δ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    rw [show -s - δ = -(s + δ) by ring]
    calc _ ≤ _ := h1
      _ = 2 ^ (s + δ) * ‖ω‖ ^ (-(s + δ)) := by rw [div_inv_eq_mul, mul_comm]
  have hsplit : ‖ω‖ ^ (-s - δ) = ‖ω‖ ^ (-δ) * ‖ω‖ ^ (-s) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hsm' := hsm _ hω1
  have hbr := rpow_le_two_rpow_bracket hn1 hs
  have hX : 0 ≤ ‖ω‖ ^ (-s) := Real.rpow_nonneg hn0.le _
  have hrem : |D.b j (ω + ζ) - jetTerm (e j) s (ω + ζ)| + |D.b j ω - jetTerm (e j) s ω| ≤
      K * ‖ω‖ ^ (-δ) * ‖ω‖ ^ (-s) := by
    calc _ ≤ Cr * (2 ^ (s + δ) * ‖ω‖ ^ (-s - δ)) + Cr * ‖ω‖ ^ (-s - δ) :=
          add_le_add (a2.trans (mul_le_mul_of_nonneg_left hp hCr)) a3
      _ = _ := by rw [hsplit]; ring
  have e1 : D.b j (ω + ζ) - D.b j ω = (D.b j (ω + ζ) - jetTerm (e j) s (ω + ζ)) +
      (jetTerm (e j) s (ω + ζ) - jetTerm (e j) s ω) - (D.b j ω - jetTerm (e j) s ω) := by ring
  rw [e1]
  have hKs : K * ‖ω‖ ^ (-δ) ≤ ε / (2 * 2 ^ s) := by
    calc K * ‖ω‖ ^ (-δ) ≤ (K + 1) * (ε / (2 * 2 ^ s * (K + 1))) :=
          mul_le_mul (by linarith) hsm' (Real.rpow_nonneg hn0.le _) (by linarith)
      _ = ε / (2 * 2 ^ s) := by field_simp
  calc _ ≤ |D.b j (ω + ζ) - jetTerm (e j) s (ω + ζ)| + |jetTerm (e j) s (ω + ζ) - jetTerm (e j) s ω| +
        |D.b j ω - jetTerm (e j) s ω| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K * ‖ω‖ ^ (-δ) * ‖ω‖ ^ (-s) + ε / (2 * 2 ^ s) * ‖ω‖ ^ (-s) := by linarith
    _ ≤ ε / (2 * 2 ^ s) * ‖ω‖ ^ (-s) + ε / (2 * 2 ^ s) * ‖ω‖ ^ (-s) := by
        gcongr
    _ = ε / 2 ^ s * ‖ω‖ ^ (-s) := by ring
    _ ≤ ε / 2 ^ s * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = ε * (1 + ‖ω‖) ^ (-s) := by field_simp

/-- The numerator `e_j(û) + |u|^{2β+γ_j} Ψ_j(u)` of `g_j`. -/
def gNum (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) (u : Freq d) : ℝ :=
  e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u

omit M in
lemma gDir_eq_div (h0 : γ 0 = 0) (j : Fin (J + 1)) (u : Freq d) :
    gDir e β γ j u = gNum e β γ j u / gNum e β γ 0 u := by
  simp [gDir, gNum, h0]

/-- **The folded basis function** (Lemma `lem:alias` and homogeneity of the jet terms):
`|b_{j,h}(k) - |k|^{-2β-γ_j}(e_j(k̂) + |hk|^{2β+γ_j}Ψ_j(hk))| ≤ C|k|^{-2β-γ_j-δ}` on `𝒦_N`, `|k| ≥ 1`. -/
theorem fold_b_approx (j : Fin (J + 1)) : ∃ δ > 0, ∃ C, ∃ h2 > 0, ∀ N, D.h N ≤ h2 → ∀ k ∈ D.K N,
    1 ≤ ‖freqPt D.L k‖ →
    |foldE (D.h N) (gE (D.b j)) (freqPt D.L k) -
      ‖freqPt D.L k‖ ^ (-(2 * β + γ j)) * gNum e β γ j (D.h N • freqPt D.L k)| ≤
      C * ‖freqPt D.L k‖ ^ (-(2 * β + γ j) - δ) := by
  set s := 2 * β + γ j
  have hs0 : 0 ≤ s := by linarith [M.beta_nonneg, M.gamma_nonneg j]
  have hsd : (d : ℝ) < s := by linarith [M.two_beta, M.gamma_nonneg j]
  obtain ⟨δ, hδ, Cr, hCr, hr⟩ := M.b_sub_jet j
  obtain ⟨E, hE⟩ := M.e_bdd
  have hc := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set κ := (2 - D.c) * π
  have hκ : 0 < κ := mul_pos (by linarith) Real.pi_pos
  set t := s + δ
  have ht : (d : ℝ) < t := by linarith
  refine ⟨δ, hδ, Cr + Cr * κ ^ (-t) * latticeZeta d t * (D.c * π) ^ t, κ, hκ, fun N hN k hk hk1 => ?_⟩
  set h := D.h N
  have hh : 0 < h := M.design.h_pos N
  set k' := freqPt D.L k
  have hk0 : 0 < ‖k'‖ := by linarith
  have hkh : ‖k'‖ ≤ D.c * π / h := M.norm_freq_le hk
  have hsep : ∀ p, p ≠ 0 → κ * ‖latticePt d 1 p‖ / h ≤ ‖k' + latticePt d (2 * π / h) p‖ :=
    fun p hp => sep_ball hh hkh hp
  set L := fun q : Fin d → ℤ => latticePt d (2 * π / h) q
  -- the jet and remainder tails
  have hjet : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖jetTerm (e j) s ξ‖ ≤ |E| * ‖ξ‖ ^ (-s) := by
    intro ξ hξ
    have hξ0 : 0 < ‖ξ‖ := by linarith
    rw [Real.norm_eq_abs, jetTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    exact mul_le_mul_of_nonneg_right ((hE j _ (normalize_mem_sphere (norm_pos_iff.1 hξ0))).trans
      (le_abs_self _)) (Real.rpow_nonneg hξ0.le _)
  have hrem : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖D.b j ξ - jetTerm (e j) s ξ‖ ≤ Cr * ‖ξ‖ ^ (-t) := by
    intro ξ hξ; rw [Real.norm_eq_abs, show -t = -s - δ by ring]; exact hr ξ hξ
  obtain ⟨hGs, -⟩ := alias_tail_le (E := ℝ) hsd (abs_nonneg E) hjet hκ hh hN k' hsep
  obtain ⟨hHs, hHb⟩ := alias_tail_le (E := ℝ) ht hCr hrem hκ hh hN k' hsep
  set G := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else jetTerm (e j) s (k' + L q)
  set H := fun q : Fin d → ℤ => if q = 0 then (0 : ℝ) else D.b j (k' + L q) - jetTerm (e j) s (k' + L q)
  have hGs' : Summable G := hGs.of_norm
  have hHs' : Summable H := hHs.of_norm
  have hI : Summable fun q : Fin d → ℤ => if q = 0 then D.b j k' else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]
  have hterm : ∀ q, gE (D.b j) (WithLp.ofLp k' + (2 * π / h) • intVec q) =
      (if q = 0 then D.b j k' else 0) + G q + H q := by
    intro q
    rw [gE_of_even (M.basis.even j), toLp_fold]
    by_cases hq : q = 0
    · subst hq
      have : latticePt d (2 * π / h) (0 : Fin d → ℤ) = 0 := by ext i; simp
      simp [G, H, L, this]
    · simp only [G, H, ite_eq_right hq]; ring
  have hfold : foldE h (gE (D.b j)) k' = D.b j k' + ∑' q, G q + ∑' q, H q := by
    simp only [foldE, foldSum]
    rw [tsum_congr hterm, (hI.add hGs').tsum_add hHs', hI.tsum_add hGs', tsum_ite_eq]
  -- the jet aliases are `h^s Ψ_j(hk)`
  have hGΨ : ∑' q, G q = h ^ s * aliasSum (e j) s (h • k') := by
    have e1 : ∀ q, G q = h ^ s * (if q = 0 then 0 else jetTerm (e j) s (h • k' + latticePt d (2 * π) q)) := by
      intro q
      by_cases hq : q = 0
      · simp [G, hq]
      · simp only [G, ite_eq_right hq]
        have : k' + L q = h⁻¹ • (h • k' + latticePt d (2 * π) q) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
          congr 1
          simp only [L]
          rw [show 2 * π / h = h⁻¹ * (2 * π) by ring, latticePt_mul_smul]
        rw [this, jetTerm_inv_smul s hh]
    rw [tsum_congr e1, tsum_mul_left]
    congr 1
    unfold aliasSum
    have := tsum_subtype ({p : Fin d → ℤ | p ≠ 0})
      (fun p => jetTerm (e j) s (h • k' + latticePt d (2 * π) p))
    simp only [jetTerm] at this ⊢
    refine Eq.trans ?_ this.symm
    congr 1; funext q
    by_cases hq : q = 0 <;> simp [hq, Set.indicator_apply]
  -- the model term
  have hmodel : ‖k'‖ ^ (-s) * gNum e β γ j (h • k') = jetTerm (e j) s k' + h ^ s * aliasSum (e j) s (h • k') := by
    have hn : ‖h • k'‖ = h * ‖k'‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
    have hdir : ‖h • k'‖⁻¹ • (h • k') = ‖k'‖⁻¹ • k' := by
      rw [hn, smul_smul, mul_inv, mul_comm h⁻¹ ‖k'‖⁻¹, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]
    have hpow : ‖k'‖ ^ (-s) * (h * ‖k'‖) ^ s = h ^ s := by
      rw [Real.mul_rpow hh.le hk0.le, Real.rpow_neg hk0.le]
      field_simp
    simp only [gNum, jetTerm]
    rw [hdir, hn, mul_add, ← mul_assoc, hpow]
    ring
  rw [hmodel, hfold]
  have hhs : h ^ t ≤ (D.c * π) ^ t * ‖k'‖ ^ (-t) := by
    have h1 : h ≤ D.c * π / ‖k'‖ := by rw [le_div_iff₀ hk0]; rwa [le_div_iff₀ hh, mul_comm] at hkh
    calc h ^ t ≤ (D.c * π / ‖k'‖) ^ t := Real.rpow_le_rpow hh.le h1 (by linarith)
      _ = _ := by rw [Real.div_rpow (by positivity) hk0.le, Real.rpow_neg hk0.le, div_eq_mul_inv]
  have hrk := hr k' hk1
  have hHb' : |∑' q, H q| ≤ Cr * κ ^ (-t) * latticeZeta d t * h ^ t := by
    rw [← Real.norm_eq_abs]; exact hHb
  have e2 : D.b j k' + ∑' q, G q + ∑' q, H q - (jetTerm (e j) s k' + h ^ s * aliasSum (e j) s (h • k')) =
      (D.b j k' - jetTerm (e j) s k') + ∑' q, H q := by rw [hGΨ]; ring
  rw [e2, show -s - δ = -t by ring]
  rw [show -s - δ = -t by ring] at hrk
  have hz := latticeZeta_nonneg (d := d) t
  calc _ ≤ |D.b j k' - jetTerm (e j) s k'| + |∑' q, H q| := abs_add_le _ _
    _ ≤ Cr * ‖k'‖ ^ (-t) + Cr * κ ^ (-t) * latticeZeta d t * ((D.c * π) ^ t * ‖k'‖ ^ (-t)) :=
        add_le_add hrk (hHb'.trans (mul_le_mul_of_nonneg_left hhs (by positivity)))
    _ = _ := by ring

omit M in
/-- `|(x_j+e_j)/(x_0+e_0) - x_j/x_0| ≤ 4Gη/m²` for `x_0 ≥ m > 0`, `|x_0|, |x_j| ≤ G`, `|e_i| ≤ η ≤ m/2`. -/
lemma ratio_close {x0 xj e0 ej m G η : ℝ} (hm : 0 < m) (hx0 : m ≤ x0) (hx0G : |x0| ≤ G) (hxj : |xj| ≤ G)
    (he0 : |e0| ≤ η) (hej : |ej| ≤ η) (hη : η ≤ m / 2) :
    |(xj + ej) / (x0 + e0) - xj / x0| ≤ 4 * G * η / m ^ 2 := by
  have hx0p : 0 < x0 := hm.trans_le hx0
  have hd : m / 2 ≤ x0 + e0 := by have := (abs_le.1 he0).1; linarith
  have hdp : 0 < x0 + e0 := by linarith
  have e1 : (xj + ej) / (x0 + e0) - xj / x0 = (ej * x0 - e0 * xj) / ((x0 + e0) * x0) := by
    field_simp; ring
  rw [e1, abs_div, abs_of_pos (mul_pos hdp hx0p)]
  have hG : 0 ≤ G := (abs_nonneg _).trans hxj
  have hη0 : 0 ≤ η := (abs_nonneg _).trans he0
  have hnum : |ej * x0 - e0 * xj| ≤ 2 * G * η := by
    calc _ ≤ |ej| * |x0| + |e0| * |xj| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ η * G + η * G := by gcongr
      _ = 2 * G * η := by ring
  have hden : m / 2 * m ≤ (x0 + e0) * x0 := mul_le_mul hd hx0 hm.le hdp.le
  rw [div_le_div_iff₀ (mul_pos hdp hx0p) (by positivity)]
  calc |ej * x0 - e0 * xj| * m ^ 2 ≤ 2 * G * η * m ^ 2 := by gcongr
    _ = 4 * G * η * (m / 2 * m) := by ring
    _ ≤ 4 * G * η * ((x0 + e0) * x0) := by gcongr

/-- The numerator of `g_j` is bounded on `{0 < |u| ≤ cπ}`. -/
theorem gNum_bdd (j : Fin (J + 1)) : ∃ G ≥ 0, ∀ u ∈ puncBall d (D.c * π), |gNum e β γ j u| ≤ G := by
  have H := M.gcHyp
  obtain ⟨Me, hMe⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont j)
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall (0 : Freq d) (D.c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias j _ (H.s_gt j))
  have ha : 0 ≤ 2 * β + γ j := by linarith [H.beta_pos, H.gamma_nonneg j]
  refine ⟨|Me| + (D.c * π) ^ (2 * β + γ j) * |MΨ|, by have := H.r_pos; positivity, fun u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have hn1 : |e j (‖u‖⁻¹ • u)| ≤ |Me| := by
    have := hMe _ (normalize_mem_sphere hu0); rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hn2 : |aliasSum (e j) (2 * β + γ j) u| ≤ |MΨ| := by
    have := hMΨ u hu.1; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hn3 : ‖u‖ ^ (2 * β + γ j) ≤ (D.c * π) ^ (2 * β + γ j) := Real.rpow_le_rpow (norm_nonneg _) hur ha
  have hn4 : 0 ≤ ‖u‖ ^ (2 * β + γ j) := Real.rpow_nonneg (norm_nonneg _) _
  unfold gNum
  refine (abs_add_le _ _).trans (add_le_add hn1 ?_)
  rw [abs_mul, abs_of_nonneg hn4]
  exact mul_le_mul hn3 hn2 (abs_nonneg _) (by have := H.r_pos; positivity)

/-- **`B^h_j(k) = |k|^{-2β-γ_j}{(2π)^d‖χ‖² g_j^{num}(hk) + o(1)}`** uniformly on `𝒦_N`. -/
theorem B_approx (i : Fin (J + 1)) : ∀ η > 0, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N,
    ρ ≤ ‖freqPt D.L k‖ →
    |gridB (D.b i) D.χ (D.h N) (D.t N) (freqPt D.L k) - ‖freqPt D.L k‖ ^ (-(2 * β + γ i)) *
      ((2 * π) ^ d * (∫ x, D.χ x ^ 2) * gNum e β γ i (D.h N • freqPt D.L k))| ≤
      η * ‖freqPt D.L k‖ ^ (-(2 * β + γ i)) := by
  intro η hη
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2)
  have hcχ : 0 ≤ cχ := by positivity
  have hsd : (d : ℝ) < 2 * β + γ i := by linarith [M.two_beta, M.gamma_nonneg i]
  obtain ⟨A, hA⟩ := M.abs_b_le_gamma i
  obtain ⟨ρ1, h1, hh1, H1⟩ := M.gridB_smooth hsd (M.basis.meas i) (M.basis.even i) hA (M.b_slow i) (η / 2)
    (by positivity)
  obtain ⟨δ, hδ, C, h2, hh2, H2⟩ := M.fold_b_approx i
  obtain ⟨ρ3, hρ3, H3⟩ := exists_rpow_neg_le hδ (by positivity : 0 < η / (2 * (cχ * |C| + 1)))
  refine ⟨max ρ1 ρ3, min h1 h2, lt_min hh1 hh2, fun N hN k hk hkρ => ?_⟩
  set k' := freqPt D.L k
  have hk1 : 1 ≤ ‖k'‖ := hρ3.trans ((le_max_right _ _).trans hkρ)
  have hk0 : 0 < ‖k'‖ := by linarith
  have a1 := H1 N (hN.trans (min_le_left _ _)) k hk ((le_max_left _ _).trans hkρ)
  have a2 := H2 N (hN.trans (min_le_right _ _)) k hk hk1
  have a3 := H3 ‖k'‖ ((le_max_right _ _).trans hkρ)
  set s := 2 * β + γ i
  have hsplit : ‖k'‖ ^ (-s - δ) = ‖k'‖ ^ (-δ) * ‖k'‖ ^ (-s) := by
    rw [← Real.rpow_add hk0]; ring_nf
  have hX : 0 ≤ ‖k'‖ ^ (-s) := Real.rpow_nonneg hk0.le _
  have e1 : gridB (D.b i) D.χ (D.h N) (D.t N) k' - ‖k'‖ ^ (-s) * (cχ * gNum e β γ i (D.h N • k')) =
      (gridB (D.b i) D.χ (D.h N) (D.t N) k' - cχ * foldE (D.h N) (gE (D.b i)) k') +
      cχ * (foldE (D.h N) (gE (D.b i)) k' - ‖k'‖ ^ (-s) * gNum e β γ i (D.h N • k')) := by ring
  rw [e1]
  have hb2 : cχ * |foldE (D.h N) (gE (D.b i)) k' - ‖k'‖ ^ (-s) * gNum e β γ i (D.h N • k')| ≤
      η / 2 * ‖k'‖ ^ (-s) := by
    calc _ ≤ cχ * (|C| * ‖k'‖ ^ (-s - δ)) :=
          mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_nonneg hk0.le _))) hcχ
      _ = (cχ * |C|) * ‖k'‖ ^ (-δ) * ‖k'‖ ^ (-s) := by rw [hsplit]; ring
      _ ≤ (cχ * |C| + 1) * (η / (2 * (cχ * |C| + 1))) * ‖k'‖ ^ (-s) := by
          gcongr
          · linarith
      _ = η / 2 * ‖k'‖ ^ (-s) := by field_simp
  calc _ ≤ |gridB (D.b i) D.χ (D.h N) (D.t N) k' - cχ * foldE (D.h N) (gE (D.b i)) k'| +
        |cχ * (foldE (D.h N) (gE (D.b i)) k' - ‖k'‖ ^ (-s) * gNum e β γ i (D.h N • k'))| := abs_add_le _ _
    _ ≤ η / 2 * ‖k'‖ ^ (-s) + η / 2 * ‖k'‖ ^ (-s) := by
        rw [abs_mul, abs_of_nonneg hcχ]; exact add_le_add a1 hb2
    _ = η * ‖k'‖ ^ (-s) := by ring

/-- **The smoothing lemma for the regressors** (companion paper, "Regressors and remainder"):
`a^h_j(k) = |k|^{-γ_j} g_j(hk) + o(|k|^{-γ_j})`, uniformly in `h_N ≤ h₁` and `k ∈ 𝒦_N` with `|k| ≥ ρ`. -/
theorem a_smooth (j : Fin (J + 1)) : ∀ ε > 0, ∃ ρ : ℝ, ∃ h1 > 0, ∀ N, D.h N ≤ h1 → ∀ k ∈ D.K N,
    ρ ≤ ‖freqPt D.L k‖ →
    |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| ≤ ε * ‖freqPt D.L k‖ ^ (-γ j) := by
  intro ε hε
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2)
  have hcχ : 0 < cχ := by
    have := integral_norm_sq_chiHat_pos M.isTaper (GridModelPaper.chi_ne M)
    rw [integral_norm_sq_chiHat M.isTaper] at this; exact this
  obtain ⟨m, hm, hden⟩ := M.gcHyp.exists_den_lb
  obtain ⟨Gj, hGj0, hGj⟩ := M.gNum_bdd j
  obtain ⟨G0, hG00, hG0⟩ := M.gNum_bdd 0
  set m' := cχ * m
  have hm' : 0 < m' := mul_pos hcχ hm
  set G' := cχ * (Gj + G0)
  have hG' : 0 ≤ G' := by positivity
  set η := min (m' / 2) (ε * m' ^ 2 / (4 * G' + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨ρj, hj1, hhj, Hj⟩ := M.B_approx j η hη
  obtain ⟨ρ0, h01, hh0, H0⟩ := M.B_approx 0 η hη
  refine ⟨max ρj ρ0, min hj1 h01, lt_min hhj hh0, fun N hN k hk hkρ => ?_⟩
  set k' := freqPt D.L k
  have hk0 : 0 < ‖k'‖ := M.norm_freq_pos hk
  have hh := M.design.h_pos N
  have aj := Hj N (hN.trans (min_le_left _ _)) k hk ((le_max_left _ _).trans hkρ)
  have a0 := H0 N (hN.trans (min_le_right _ _)) k hk ((le_max_right _ _).trans hkρ)
  have hpunc : D.h N • k' ∈ puncBall d (D.c * π) := by
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hh.le]
      have := M.norm_freq_le hk
      rwa [le_div_iff₀ hh, mul_comm] at this
    · simp only [Set.mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hh.ne', norm_pos_iff.1 hk0⟩
  set X0 := cχ * gNum e β γ 0 (D.h N • k')
  set Xj := cχ * gNum e β γ j (D.h N • k')
  have hX0 : m' ≤ X0 := by
    have := hden _ hpunc
    have h' : gNum e β γ 0 (D.h N • k') = e 0 (‖D.h N • k'‖⁻¹ • (D.h N • k')) +
        ‖D.h N • k'‖ ^ (2 * β) * aliasSum (e 0) (2 * β) (D.h N • k') := by
      simp [gNum, M.gamma_zero]
    rw [← h'] at this
    exact mul_le_mul_of_nonneg_left this hcχ.le
  have hX0G : |X0| ≤ G' := by
    rw [abs_mul, abs_of_pos hcχ]
    exact mul_le_mul_of_nonneg_left ((hG0 _ hpunc).trans (by linarith)) hcχ.le
  have hXjG : |Xj| ≤ G' := by
    rw [abs_mul, abs_of_pos hcχ]
    exact mul_le_mul_of_nonneg_left ((hGj _ hpunc).trans (by linarith)) hcχ.le
  set sj := 2 * β + γ j
  set s0 := 2 * β + γ 0
  have hs0 : s0 = 2 * β := by simp [s0, M.gamma_zero]
  have hpj : 0 < ‖k'‖ ^ (-sj) := Real.rpow_pos_of_pos hk0 _
  have hp0 : 0 < ‖k'‖ ^ (-s0) := Real.rpow_pos_of_pos hk0 _
  set Bj := gridB (D.b j) D.χ (D.h N) (D.t N) k'
  set B0 := gridB (D.b 0) D.χ (D.h N) (D.t N) k'
  set uj := Bj / ‖k'‖ ^ (-sj)
  set u0 := B0 / ‖k'‖ ^ (-s0)
  have huj : |uj - Xj| ≤ η := by
    have : uj - Xj = (Bj - ‖k'‖ ^ (-sj) * Xj) / ‖k'‖ ^ (-sj) := by simp only [uj]; field_simp
    rw [this, abs_div, abs_of_pos hpj, div_le_iff₀ hpj]; exact aj
  have hu0 : |u0 - X0| ≤ η := by
    have : u0 - X0 = (B0 - ‖k'‖ ^ (-s0) * X0) / ‖k'‖ ^ (-s0) := by simp only [u0]; field_simp
    rw [this, abs_div, abs_of_pos hp0, div_le_iff₀ hp0]; exact a0
  have hR := ratio_close hm' hX0 hX0G hXjG hu0 huj (min_le_left _ _)
  rw [add_sub_cancel, add_sub_cancel] at hR
  have hsplit : ‖k'‖ ^ (-sj) = ‖k'‖ ^ (-γ j) * ‖k'‖ ^ (-s0) := by
    rw [hs0, ← Real.rpow_add hk0]; congr 1; simp only [sj]; ring
  have ha : D.a N k j = ‖k'‖ ^ (-γ j) * (uj / u0) := by
    show Bj / B0 = _
    simp only [uj, u0]; rw [hsplit]; field_simp
  have hg : gDir e β γ j (D.h N • k') = Xj / X0 := by
    rw [gDir_eq_div M.gamma_zero]; simp only [Xj, X0]; rw [mul_div_mul_left _ _ hcχ.ne']
  rw [ha, hg, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 _), mul_comm ε]
  refine mul_le_mul_of_nonneg_left (hR.trans ?_) (Real.rpow_nonneg hk0.le _)
  have h2 : η ≤ ε * m' ^ 2 / (4 * G' + 1) := min_le_right _ _
  rw [div_le_iff₀ (by positivity)]
  calc 4 * G' * η ≤ (4 * G' + 1) * η := by nlinarith
    _ ≤ (4 * G' + 1) * (ε * m' ^ 2 / (4 * G' + 1)) := by gcongr
    _ = ε * m' ^ 2 := by field_simp

end Microergodic.GridModelPaper
