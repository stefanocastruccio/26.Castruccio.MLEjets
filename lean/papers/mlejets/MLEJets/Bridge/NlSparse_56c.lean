import MLEJets.Bridge.NlSparseStat_56c

/-!
# `lem:nlsparse` (supp/tool_far.tex), full statement

Designs `x n : Fin n → ℝ^d` (repeated locations allowed), `𝒢 = ClassG d β₋ β₊ c C` (`NlSparseClass_56c`), taper
`χ ∈ C_c^∞`, `χ ≢ 0`, supported in a cube of side `L_χ` and in the compact set `K₁ ⊂ D°` of the design hypothesis; open
half-space `{⟨v,ω⟩ > 0}`; `R = ⌈𝓛²⌉`; `𝒦_R = KR L_χ R K v`; `𝐗 = statX · Y` with `X_k = ∑_t a_t(χe^{-i⟨k,·⟩})Y(t)`;
`φ_g = g`, `κ = kap χ = ½(2π)^d‖χ‖₂²`; `normX … g Σ[g] = D_g^{-1/2}A[g]D_g^{-1/2}`, `normX … f₀ I = D_{f₀}^{-1/2}A^εD_{f₀}^{-1/2}`.

| paper | Lean |
|---|---|
| design hypotheses of (a): fill distance `≤ C₀n^{-1/d}` on a compact `K₂ ⊂ D°` (`prop:nlorders`), or `ass:nlregular` | `FillDesign`, `NlRegDesign` |
| design hypothesis of (b): `ass:quasi` (fill distance and separation) | `QuasiDesign` |
| the weights: `gd-lem:lpr` on a maximal separated subset `T'`, or `lem:nllpr` on the whole design | `Admissible`: (W1)-(W4), `h ≤ n^{-1/d+δ}` (`≤ C_hn^{-1/d}` in (b)), Bessel constant `≤ κ₀/n`; the first conclusion says that such weights exist, the second holds for all of them |
| (a): (FR2) with `ε_n = C𝓛^{-κ₂}`, `ε'_n = CM_n^{-2β₀}`, `𝓛 = log N_n`, `M_n = 𝓛^{κ₁}`, `K = N_n/M_n` | `lem_nlsparse_a_paper_56c` (`s²` in any bounded range `[0, S]`) |
| (b): (FR2) with `ε_n = C(𝓛^{-κ₁b₋}log 𝓛 + τ_𝓛 + 𝓛^{-2M+2d})` for every `M`, `ε'_n = 0`; `𝓛 = (1/d)log n`, `K = n^{1/d}𝓛^{-κ₁}` | `lem_nlsparse_b_paper_56c` (without the nonnegative term `τ_𝓛`, so stronger) |
| `𝒢` contains `f₀` and the upper brackets | `FarSetting.classG` |

The degree condition `(m+1)(1/d-1/(2β₀)) > d/(2β₀)` is a hypothesis under the fill-distance condition and is derived under
`ass:nlregular`, as in the paper. No `sorry`, no `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace MLEJets.Far56c

variable {d : ℕ}

/-- **Fill distance `≤ C₀n^{-1/d}`** on a compact `K₂ ⊂ D°`, with `K₁ ⊂ K₂°` (hypothesis of `prop:nlorders`). -/
def FillDesign (D K₁ : Set (EuclideanSpace ℝ (Fin d))) (x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ K₂ : Set (EuclideanSpace ℝ (Fin d)), IsCompact K₂ ∧ K₂ ⊆ interior D ∧ (interior K₂).Nonempty ∧ K₁ ⊆ interior K₂ ∧
    ∃ C₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y ∈ K₂, ∃ j, dist (x n j) y ≤ C₀ * (n : ℝ) ^ (-(1 / (d : ℝ)))

/-- **`ass:quasi`** (with the separation, as the smoothness is involved). -/
def QuasiDesign (D K₁ : Set (EuclideanSpace ℝ (Fin d))) (x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  FillDesign D K₁ x ∧ ∃ cs > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j →
    cs * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n i) (x n j)

/-- **`ass:nlregular`** with degree `m` and set `K₁`. -/
def NlRegDesign (D K₁ : Set (EuclideanSpace ℝ (Fin d))) (β₀ : ℝ) (m : ℕ) (x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  max d 1 ≤ m ∧ 2 * β₀ < 2 * (m : ℝ) + 2 + d ∧ 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / (2 * β₀) ∧
  K₁ ⊆ interior D ∧ (interior K₁).Nonempty ∧ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    (∀ δ > 0, ∀ᶠ n : ℕ in atTop, r n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ᶠ n : ℕ in atTop, MLEJets.Part1Lower.NlRegularAt m (x n) (n : ℝ) (r n) c₁ C₁ K₁

/-- Weights with (W1)-(W4) on a sub-design `x ∘ e`, bandwidth `h ≤ hmax`, Bessel constant `κ ≤ κ₀/n`. -/
structure Admissible {n k : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ)
    (CW κ₀ hmax : ℝ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ) : Prop where
  inj : Function.Injective e
  h_pos : 0 < h
  h_le : h ≤ hmax
  κ_le : κ ≤ κ₀ / n
  weights : IsLPRWeights (fun i => x (e i)) u K₁ h CW κ m

/-- The weights of `gd-lem:lpr` on a maximal separated subset are admissible, `h = C n^{-1/d}`. -/
lemma FillDesign.exists_weights (hd : 1 ≤ d) {D K₁ : Set (EuclideanSpace ℝ (Fin d))}
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hK₁ : IsCompact K₁) (h : FillDesign D K₁ x) (m : ℕ) :
    ∃ Ch > (0 : ℝ), ∃ CW κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ (Ch * (n : ℝ) ^ (-(1 / (d : ℝ)))) e u h κ := by
  obtain ⟨K₂, hK₂, -, -, hsub, C₀, hfill⟩ := h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_subset_of_compact hK₁ hsub
  set Ch := max C₀ 1
  have hCh : 0 < Ch := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlim : Tendsto (fun n : ℕ => 4 * markovConst d m * (Ch * (n : ℝ) ^ (-(1 / (d : ℝ))))) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp
      tendsto_natCast_atTop_atTop).const_mul Ch).const_mul (4 * markovConst d m)
    simpa using this
  refine ⟨Ch, hCh, lprCW d m, lprKappa d m * Ch ^ d, mul_nonneg (lprKappa_nonneg d m) (by positivity), ?_⟩
  filter_upwards [hfill, hlim.eventually (ge_mem_nhds hδ), eventually_ge_atTop 1] with n hn hs hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hh0 : 0 < Ch * (n : ℝ) ^ (-(1 / (d : ℝ))) := by positivity
  obtain ⟨k, e, u, he, -, hW⟩ := exists_isLPRWeights_sub m (x n) hh0 K₁ K₂ hK₁.isClosed.measurableSet
    (fun y hy => by
      obtain ⟨j, hj⟩ := hn y hy
      exact ⟨j, hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩)
    (fun y hy => (closedBall_subset_closedBall hs).trans (hball y hy))
  refine ⟨k, e, u, _, _, he, hh0, le_rfl, le_of_eq ?_, hW⟩
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul hn0.le,
    show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
  ring

/-- The weights of `lem:nllpr` on the whole design are admissible. -/
lemma NlRegDesign.exists_weights {D K₁ : Set (EuclideanSpace ℝ (Fin d))} {β₀ : ℝ} {m : ℕ}
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hK₁ : IsCompact K₁) (h : NlRegDesign D K₁ β₀ m x) :
    ∃ CW κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ ((n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) e u h κ := by
  obtain ⟨-, -, -, -, -, r, hr0, hr, c₁, C₁, hc₁, hcC, hreg⟩ := h
  have hC₁ : 0 < C₁ := hc₁.trans_le hcC
  refine ⟨nllprCW d m c₁ C₁, nllprKappa d m c₁, ?_, fun δ hδ => ?_⟩
  · unfold nllprKappa
    have := measureReal_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (s := Metric.ball 0 1)
    positivity
  · filter_upwards [hr δ hδ, hreg] with n h1 h2
    exact ⟨n, id, _, r n, _, Function.injective_id, h2.2.1, h1, le_rfl,
      isLPRWeights_nllpr m (x n) h2.1 h2.2.1 hc₁ K₁ hK₁.isClosed.measurableSet h2.2.2.1 h2.2.2.2.1
        h2.2.2.2.2⟩

/-- The degree condition of (a) under `ass:nlregular`. -/
lemma degree_of_nlreg (hd : 1 ≤ d) {β₀ : ℝ} (hβ₀ : 0 < β₀) {m : ℕ}
    (h : 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / (2 * β₀)) :
    (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set y := (d : ℝ) / (2 * β₀)
  have hy : 0 < y := by positivity
  rw [div_lt_iff₀ (by positivity)] at h
  have e : ((m : ℝ) + 1) * (1 / d - 1 / (2 * β₀)) = (m + 1) * (1 - y) / d := by simp only [y]; field_simp
  rw [e, lt_div_iff₀ hd0]
  nlinarith

/-- **Lemma `lem:nlsparse`(a), with noise.** For every `κ₂` and every bound `Smax` of the noise variances, uniformly over
`g ∈ 𝒢`, over the densities `f₀` with smoothness `β₀`, and over all admissible weights. -/
theorem lem_nlsparse_a_paper_56c (hd : 1 ≤ d) {βlo βhi β₀ c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo)
    (hlo : βlo ≤ β₀) (hhi : β₀ ≤ βhi) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hL : 0 < Lχ) (hsupp : Function.support χ ⊆ Taper.cube a0 Lχ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {D K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁)
    (hχK : ∀ x, x ∉ K₁ → χ x = 0) (m : ℕ) (hm2 : 2 * (βhi + 1) < 2 * (m : ℝ) + 2 + d)
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)}
    (hdes : (FillDesign D K₁ x ∧ (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀))) ∨ NlRegDesign D K₁ β₀ m x)
    (κ₁ : ℝ) {κ₂ : ℝ} (hκ₂ : 0 < κ₂) (Smax : ℝ) (hSm : 0 ≤ Smax) :
    ∃ CW κ₀ : ℝ, ∃ δ > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log ((n : ℝ) ^ (1 / (2 * β₀)))
      let K := (n : ℝ) ^ (1 / (2 * β₀)) / L ^ κ₁
      let R := ⌈L ^ 2⌉₊
      let S := KR Lχ R K v
      (∃ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ ((n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) e u h κ) ∧
      ∀ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ ((n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) e u h κ →
        (∀ g, ClassG d βlo βhi c C g →
          ‖normX χ Lχ R S u g (specCov volume (fun i => x n (e i)) g) - 1‖ ≤ C' * L ^ (-κ₂)) ∧
        (statX χ Lχ R S u * (statX χ Lχ R S u)ᵀ).PosSemidef ∧
        ∀ f₀ : EuclideanSpace ℝ (Fin d) → ℝ, ClassGb β₀ c C f₀ → ∀ s2, 0 ≤ s2 → s2 ≤ Smax →
          s2 * ‖normX χ Lχ R S u f₀ 1‖ ≤ C' * (L ^ κ₁) ^ (-(2 * β₀)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ₀ : 0 < β₀ := by linarith
  -- weights
  have hw : ∃ CW κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ ((n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) e u h κ := by
    rcases hdes with ⟨h, -⟩ | h
    · obtain ⟨Ch, hCh, CW, κ₀, hκ₀, hev⟩ := h.exists_weights hd hK₁ m
      refine ⟨CW, κ₀, hκ₀, fun δ hδ => ?_⟩
      have hT := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [hev, hT.eventually_ge_atTop Ch, eventually_ge_atTop 1] with n ⟨k, e, u, h, κ, hA⟩ h2 hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      refine ⟨k, e, u, h, κ, hA.inj, hA.h_pos, hA.h_le.trans ?_, hA.κ_le, hA.weights⟩
      rw [Real.rpow_add hn0, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · exact h.exists_weights hK₁
  have hm : (d : ℝ) / (2 * β₀) < (m + 1) * (1 / d - 1 / (2 * β₀)) := by
    rcases hdes with ⟨-, h⟩ | h
    · exact h
    · exact degree_of_nlreg hd hβ₀ h.2.2.1
  obtain ⟨CW, κ₀, hκ₀, hw⟩ := hw
  obtain ⟨δ, hδ, C', hC', n₀, H⟩ := nlsparse_a_weights_56c hd hc hC hβ hlo hhi hχ hne a0 hL hsupp hv m hm hm2 κ₁ hκ₂ CW κ₀
    hκ₀ Smax hSm
  refine ⟨CW, κ₀, δ, hδ, C', hC', ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hw δ hδ, hnat.eventually_ge_atTop n₀, eventually_ge_atTop 1] with n h1 h2 hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have eL : Real.log ((n : ℝ) ^ (1 / (2 * β₀))) = nlLsc β₀ n := by rw [Real.log_rpow hn0]; unfold nlLsc; ring
  have eK : (n : ℝ) ^ (1 / (2 * β₀)) / nlLsc β₀ n ^ κ₁ = nlK β₀ κ₁ n := by unfold nlK; rw [div_eq_inv_mul]
  intro L K R S
  refine ⟨h1, fun k e u h κ hA => ?_⟩
  have := H n h2 k (fun i => x n (e i)) u K₁ h κ hA.weights hχK hA.h_le hA.κ_le
  have hLe : L = nlLsc β₀ n := eL
  have hKe : K = nlK β₀ κ₁ n := by simp only [K]; rw [hLe]; exact eK
  clear_value K L
  subst hLe hKe
  obtain ⟨g1, -, g3⟩ := this
  refine ⟨fun g hg => (norm_normX_sub_one_le _ _ _ _ _ _ _).trans (g1 g hg), ?_, fun f₀ hf₀ s2 hs hs' => ?_⟩
  · simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (statX χ Lχ R S u)
  · exact (mul_le_mul_of_nonneg_left (norm_normX_le _ _ _ _ _ _ _) hs).trans (g3 f₀ hf₀.lower s2 hs hs')

/-- **Lemma `lem:nlsparse`(b), quasi-uniform designs without noise.** `ε'_n = 0` since `s² = 0`. -/
theorem lem_nlsparse_b_paper_56c (hd : 1 ≤ d) {βlo βhi c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : (d : ℝ) / 2 < βlo)
    (hhi : βlo ≤ βhi) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hL : 0 < Lχ) (hsupp : Function.support χ ⊆ Taper.cube a0 Lχ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {D K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁)
    (hχK : ∀ x, x ∉ K₁ → χ x = 0) (m : ℕ) (hm : βhi + d + 1 ≤ m)
    {x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)} (hdes : QuasiDesign D K₁ x) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (M : ℝ) :
    ∃ CW κ₀ : ℝ, ∃ Ch > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := 1 / d * Real.log n
      let K := (n : ℝ) ^ (1 / (d : ℝ)) * L ^ (-κ₁)
      let R := ⌈L ^ 2⌉₊
      let S := KR Lχ R K v
      (∃ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ (Ch * (n : ℝ) ^ (-(1 / (d : ℝ)))) e u h κ) ∧
      ∀ (k : ℕ) (e : Fin k → Fin n) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (h κ : ℝ),
        Admissible (x n) K₁ m CW κ₀ (Ch * (n : ℝ) ^ (-(1 / (d : ℝ)))) e u h κ →
        ∀ g, ClassG d βlo βhi c C g →
          ‖normX χ Lχ R S u g (specCov volume (fun i => x n (e i)) g) - 1‖ ≤
            C' * (L ^ (-(κ₁ * bMin d βlo)) * Real.log L + L ^ (-(2 * M) + 2 * d)) := by
  obtain ⟨Ch, hCh, CW, κ₀, hκ₀, hw⟩ := hdes.1.exists_weights hd hK₁ m
  obtain ⟨C', hC', n₀, H⟩ := nlsparse_b_weights_56c hd hc hC hβ hhi hχ hne a0 hL hsupp hv m hm hκ₁ M CW Ch hCh
  refine ⟨CW, κ₀, Ch, hCh, C', hC', ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hw, hnat.eventually_ge_atTop n₀] with n h1 h2
  intro L K R S
  refine ⟨h1, fun k e u h κ hA g hg => (norm_normX_sub_one_le _ _ _ _ _ _ _).trans ?_⟩
  have := H n h2 k (fun i => x n (e i)) u K₁ h κ hA.weights hK₁ hχK hA.h_pos hA.h_le g hg
  have hLe : L = Real.log (n : ℝ) / d := by simp only [L]; ring
  have hKe : K = quK d κ₁ n := by simp only [K, quK]; rw [hLe]
  clear_value K L
  subst hLe hKe
  exact this

end MLEJets.Far56c

#print axioms MLEJets.Far56c.lem_nlsparse_a_paper_56c
#print axioms MLEJets.Far56c.lem_nlsparse_b_paper_56c
#print axioms MLEJets.Far56c.FarSetting.classG
