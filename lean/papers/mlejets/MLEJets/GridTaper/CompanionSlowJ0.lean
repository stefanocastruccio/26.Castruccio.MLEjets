import MLEJets.GridTaper.CompanionParsevalJ0

/-!
# Companion `thm:grid`(a), `J = 0`: local slow variation of the folded density (hypothesis (H1))

Companion paper, `appendix.tex`, Section `app:grid`, "Uniform versions": `f_h(k+ζ)/f_h(k) → 1` uniformly in
`|ζ| ≤ R`, `k ∈ C_h^δ` and small `h`, as `|k| → ∞`.

* General:
  - `norm_normalize_sub_le`: `|ω'/|ω'| - ω/|ω|| ≤ 2|ω'-ω|/|ω|`.
  - `jet_slow`: a homogeneous jet `e(ω̂)|ω|^{-s}` with `e` continuous on the sphere varies slowly:
    `|p(ω+ζ) - p(ω)| ≤ ε|ω|^{-s}` for `|ζ| ≤ R`, `|ω| ≥ ρ`. The proof uses uniform continuity of `e` on the sphere.
  - `locSlow_foldE_of_slow`: slow variation of `G ≥ 0` at infinity passes to the folding `G_h`. Every alias
    `k + 2πq/h` (`q ≠ 0`) of `k ∈ C_h^δ` has norm `≥ π/h`.
* Model (`J = 0`):
  - `f_slow`: `f = μ₀ e₀(ω̂)|ω|^{-2β} + O(|ω|^{-2β-γR})` (`AssC.expansion` with `T = 1`, `abs_rem_le`) and
    `f ≥ c|ω|^{-2β}`.
  - `gE_slow`, **`locSlow_gE`** (H1).
  - **`thm_grid_a_J0_model`**, **`grid_pilot_J0_model`**: Theorem 5(a) and the pilot for `J = 0` with no analytic hypothesis.
-/

open MeasureTheory Filter GaussianLean GaussianLean.TaperGrid GaussianLean.Taper Metric
open scoped Real Topology

noncomputable section

namespace Microergodic.CompanionLoc

variable {d : ℕ}

/-- `|ω'/|ω'| - ω/|ω|| ≤ 2|ζ|/|ω|` for `ω' = ω + ζ`. -/
lemma norm_normalize_sub_le {ω ζ : Freq d} (hω : ω ≠ 0) (hω' : ω + ζ ≠ 0) :
    ‖‖ω + ζ‖⁻¹ • (ω + ζ) - ‖ω‖⁻¹ • ω‖ ≤ 2 * ‖ζ‖ / ‖ω‖ := by
  have ha : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hb : 0 < ‖ω + ζ‖ := norm_pos_iff.2 hω'
  have e : ‖ω + ζ‖⁻¹ • (ω + ζ) - ‖ω‖⁻¹ • ω = ‖ω‖⁻¹ • ζ + (‖ω + ζ‖⁻¹ - ‖ω‖⁻¹) • (ω + ζ) := by
    rw [sub_smul, smul_add, smul_add]; abel
  have hab : |‖ω‖ - ‖ω + ζ‖| ≤ ‖ζ‖ := by
    have := abs_norm_sub_norm_le ω (ω + ζ)
    rwa [sub_add_cancel_left, norm_neg] at this
  rw [e]
  calc _ ≤ ‖‖ω‖⁻¹ • ζ‖ + ‖(‖ω + ζ‖⁻¹ - ‖ω‖⁻¹) • (ω + ζ)‖ := norm_add_le _ _
    _ = ‖ζ‖ / ‖ω‖ + |‖ω‖ - ‖ω + ζ‖| / ‖ω‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
        have : ‖ω + ζ‖⁻¹ - ‖ω‖⁻¹ = (‖ω‖ - ‖ω + ζ‖) / (‖ω‖ * ‖ω + ζ‖) := by field_simp
        rw [this, abs_div, abs_of_pos (mul_pos ha hb)]
        field_simp
    _ ≤ ‖ζ‖ / ‖ω‖ + ‖ζ‖ / ‖ω‖ := by gcongr
    _ = 2 * ‖ζ‖ / ‖ω‖ := by ring

/-- **Slow variation of a homogeneous jet**: if `e` is continuous on the unit sphere, then
`|e(ω'/|ω'|)|ω'|^{-s} - e(ω/|ω|)|ω|^{-s}| ≤ ε|ω|^{-s}` for `ω' = ω + ζ`, `|ζ| ≤ R`, `|ω| ≥ ρ`. -/
theorem jet_slow {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) (s : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
      |jetTerm e s (ω + ζ) - jetTerm e s ω| ≤ ε * ‖ω‖ ^ (-s) := by
  obtain ⟨E0, hE0⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  set E := max E0 0
  have hE : ∀ x ∈ sphere (0 : Freq d) 1, |e x| ≤ E := fun x hx =>
    (Real.norm_eq_abs _ ▸ hE0 x hx).trans (le_max_left _ _)
  have hEn : 0 ≤ E := le_max_right _ _
  obtain ⟨δ2, hδ2, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_sphere (0 : Freq d) 1).uniformContinuousOn_of_continuous he) (ε / 4) (by positivity)
  have hct : ContinuousAt (fun t : ℝ => t ^ (-s)) 1 :=
    Real.continuousAt_rpow_const 1 (-s) (Or.inl one_ne_zero)
  set η := min 1 (ε / (2 * (E + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨δ1, hδ1, ht⟩ := Metric.continuousAt_iff.1 hct η hη
  refine ⟨max (2 * R) (max (R / δ1) (2 * R / δ2)) + 1, by positivity, fun ω ζ hω hζ => ?_⟩
  have h1 := le_max_left (2 * R) (max (R / δ1) (2 * R / δ2))
  have h2 := le_max_left (R / δ1) (2 * R / δ2)
  have h3 := le_max_right (R / δ1) (2 * R / δ2)
  have h4 := le_max_right (2 * R) (max (R / δ1) (2 * R / δ2))
  set n := ‖ω‖ with hn_def
  set n' := ‖ω + ζ‖ with hn'_def
  have hn : 0 < n := by have : 0 ≤ 2 * R := by positivity
                        linarith
  have hnn : |n' - n| ≤ ‖ζ‖ := by
    have := abs_norm_sub_norm_le (ω + ζ) ω
    rwa [add_sub_cancel_left] at this
  have hn' : 0 < n' := by
    have := (abs_le.1 hnn).1
    linarith
  have hω0 : ω ≠ 0 := norm_pos_iff.1 hn
  have hω'0 : ω + ζ ≠ 0 := norm_pos_iff.1 hn'
  set t := n' / n
  have ht0 : 0 < t := div_pos hn' hn
  have hnt : n' = t * n := by simp only [t]; field_simp
  -- `|t - 1| < δ1`
  have htd : dist t 1 < δ1 := by
    rw [Real.dist_eq]
    have : t - 1 = (n' - n) / n := by simp only [t]; field_simp
    rw [this, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
    have : R / δ1 < n := by linarith
    rw [div_lt_iff₀ hδ1] at this
    linarith
  have hB := ht htd
  rw [Real.dist_eq, Real.one_rpow] at hB
  have hB1 : |t ^ (-s) - 1| ≤ ε / (2 * (E + 1)) := hB.le.trans (min_le_right _ _)
  have hT2 : t ^ (-s) ≤ 2 := by
    have := (abs_lt.1 (hB.trans_le (min_le_left _ _))).2; linarith
  have hT0 : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht0.le _
  -- the directions
  have hsph := normalize_mem_sphere hω0
  have hsph' := normalize_mem_sphere hω'0
  have hdist : dist (n'⁻¹ • (ω + ζ)) (n⁻¹ • ω) < δ2 := by
    rw [dist_eq_norm]
    refine (norm_normalize_sub_le hω0 hω'0).trans_lt ?_
    rw [div_lt_iff₀ hn]
    have : 2 * R / δ2 < n := by linarith
    rw [div_lt_iff₀ hδ2] at this
    linarith
  have hA : |e (n'⁻¹ • (ω + ζ)) - e (n⁻¹ • ω)| ≤ ε / 4 := by
    have := hu _ hsph' _ hsph hdist
    rw [Real.dist_eq] at this; exact this.le
  have heu : |e (n⁻¹ • ω)| ≤ E := hE _ hsph
  -- the algebra
  have hpow : n' ^ (-s) = t ^ (-s) * n ^ (-s) := by rw [hnt, Real.mul_rpow ht0.le hn.le]
  have hx : jetTerm e s (ω + ζ) - jetTerm e s ω =
      n ^ (-s) * ((e (n'⁻¹ • (ω + ζ)) - e (n⁻¹ • ω)) * t ^ (-s) + e (n⁻¹ • ω) * (t ^ (-s) - 1)) := by
    simp only [jetTerm, ← hn_def, ← hn'_def, hpow]; ring
  rw [hx, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn.le _), mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)
  have hE1 : E * (ε / (2 * (E + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc _ ≤ |e (n'⁻¹ • (ω + ζ)) - e (n⁻¹ • ω)| * t ^ (-s) + |e (n⁻¹ • ω)| * |t ^ (-s) - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hT0]
    _ ≤ ε / 4 * 2 + E * (ε / (2 * (E + 1))) := by
        gcongr
    _ ≤ ε := by linarith

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Folding preserves slow variation.** If `G` has summable foldings for `h ≤ 1` and
`|G(y+ζ) - G(y)| ≤ εG(y)` for `|ζ| ≤ R` and `|y| ≥ ρ(R,ε)`, then the folded densities satisfy `LocSlow` on
`C_h^δ`, `δ ≥ 0`: all aliases of `k ∈ C_h^δ` other than `k` itself have norm `≥ π/h`. -/
theorem locSlow_foldE_of_slow {G : (Fin d → ℝ) → ℝ}
    (hsum : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ y, Summable fun q : Fin d → ℤ => G (y + (2 * π / h) • intVec q))
    (hslow : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ y : Fin d → ℝ, ρ ≤ ‖(WithLp.toLp 2 y : E)‖ →
      ∀ ζ : E, ‖ζ‖ ≤ R → |G (y + WithLp.ofLp ζ) - G y| ≤ ε * G y)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    LocSlow (fun h => foldE h G) δ := by
  intro R hR ε hε
  obtain ⟨ρ, hρ⟩ := hslow R hR ε hε
  refine ⟨ρ, min 1 (π / (|ρ| + 1)), by positivity, fun h hh hhR k hk hkρ ζ hζ => ?_⟩
  have hh1 : h ≤ 1 := hhR.trans (min_le_left _ _)
  have hhρ : |ρ| + 1 ≤ π / h := by
    rw [le_div_iff₀ hh]
    have := hhR.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hfar : ∀ q : Fin d → ℤ, ρ ≤ ‖(WithLp.toLp 2 (WithLp.ofLp k + (2 * π / h) • intVec q) : E)‖ := by
    intro q
    by_cases hq : q = 0
    · subst hq
      have : (2 * π / h) • intVec (0 : Fin d → ℤ) = 0 := by funext i; simp
      rw [this, add_zero, WithLp.toLp_ofLp]; exact hkρ
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      have hqi : (1 : ℝ) ≤ |(q i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hki : |k i| ≤ π / h := by
        have := hk i
        have : (1 - δ) * π / h ≤ π / h := by
          apply div_le_div_of_nonneg_right _ hh.le; nlinarith [Real.pi_pos]
        linarith
      have hco := abs_apply_le_norm (WithLp.toLp 2 (WithLp.ofLp k + (2 * π / h) • intVec q) : E) i
      have hval : (WithLp.toLp 2 (WithLp.ofLp k + (2 * π / h) • intVec q) : E) i =
          k i + 2 * π / h * (q i : ℝ) := by simp [intVec]
      rw [hval] at hco
      have hbig : 2 * (π / h) ≤ |2 * π / h * (q i : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / h)]
        have : 2 * (π / h) = 2 * π / h := by ring
        rw [this]; nlinarith [Real.pi_pos, (by positivity : (0 : ℝ) < 2 * π / h)]
      have htri := abs_sub_abs_le_abs_sub (2 * π / h * (q i : ℝ)) (-(k i))
      rw [abs_neg, sub_neg_eq_add, add_comm] at htri
      have := le_abs_self ρ
      linarith
  show |foldSum h G (WithLp.ofLp (ζ + k)) - foldSum h G (WithLp.ofLp k)| ≤ ε * foldSum h G (WithLp.ofLp k)
  unfold foldSum
  have hs1 := hsum h hh hh1 (WithLp.ofLp (ζ + k))
  have hs0 := hsum h hh hh1 (WithLp.ofLp k)
  rw [← hs1.tsum_sub hs0, ← tsum_mul_left]
  have hsd := (hs1.sub hs0).abs
  have hnt := norm_tsum_le_tsum_norm (hsd.congr fun q => (Real.norm_eq_abs _).symm)
  simp only [Real.norm_eq_abs] at hnt
  refine hnt.trans ?_
  · refine hsd.tsum_le_tsum (fun q => ?_) (hs0.mul_left ε)
    have e1 : WithLp.ofLp (ζ + k) + (2 * π / h) • intVec q =
        (WithLp.ofLp k + (2 * π / h) • intVec q) + WithLp.ofLp ζ := by
      rw [WithLp.ofLp_add]; abel
    rw [e1]
    exact hρ _ (hfar q) ζ hζ

end Microergodic.CompanionLoc

namespace Microergodic.GridModelPaper

open CompanionLoc

variable {d : ℕ} {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- `f ≥ c|ω|^{-2β}` for `|ω| ≥ 1`. -/
lemma f_lower : ∃ c > 0, ∀ ω : Freq d, 1 ≤ ‖ω‖ → c * ‖ω‖ ^ (-(2 * β)) ≤ f ω := by
  obtain ⟨c₁, c₂, hc₁, hb⟩ := M.density.asymp
  have hβ := M.beta_nonneg
  refine ⟨c₁ / 2 ^ (2 * β), by positivity, fun ω hω => ?_⟩
  have h1 := rpow_norm_le_bracket hβ hω
  have h2 : (0 : ℝ) < 2 ^ (2 * β) := by positivity
  calc c₁ / 2 ^ (2 * β) * ‖ω‖ ^ (-(2 * β)) ≤ c₁ / 2 ^ (2 * β) * (2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c₁ * (1 + ‖ω‖) ^ (-(2 * β)) := by field_simp
    _ ≤ f ω := (hb ω).1

/-- `|f(ω) - μ₀ e₀(ω̂)|ω|^{-2β}| ≤ K|ω|^{-2β-γR}` for `|ω| ≥ 1` (`J = 0`). -/
lemma f_jet : ∃ K ≥ 0, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    |f ω - μ 0 * jetTerm (e 0) (2 * β) ω| ≤ K * ‖ω‖ ^ (-(2 * β + γR)) := by
  obtain ⟨K1, hK1⟩ := M.abs_rem_le
  obtain ⟨T, C, hT1, -, hexp⟩ := M.basis.expansion
  have hμ := M.density.mu0_pos
  refine ⟨|K1| + μ 0 * |C|, by positivity, fun ω hω => ?_⟩
  have h0 : 0 < ‖ω‖ := by linarith
  have hp : 0 ≤ ‖ω‖ ^ (-(2 * β + γR)) := Real.rpow_nonneg h0.le _
  have hr : |f ω - μ 0 * D.b 0 ω| ≤ |K1| * ‖ω‖ ^ (-(2 * β + γR)) := by
    have := hK1 ω
    have e : (f - ∑ j, μ j • D.b j) ω = f ω - μ 0 * D.b 0 ω := by simp
    rw [e] at this
    refine this.trans ?_
    have hb := bracket_le_norm_rpow h0 (by linarith [M.beta_nonneg, M.gammaR_nonneg] : 0 ≤ 2 * β + γR)
    calc K1 * (1 + ‖ω‖) ^ (-(2 * β + γR)) ≤ |K1| * (1 + ‖ω‖) ^ (-(2 * β + γR)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ |K1| * ‖ω‖ ^ (-(2 * β + γR)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hj : |D.b 0 ω - jetTerm (e 0) (2 * β) ω| ≤ |C| * ‖ω‖ ^ (-(2 * β + γR)) := by
    have := hexp 0 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, hT1 0, M.gamma_zero, one_mul, add_zero, add_zero,
      Nat.cast_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp)
  have e : f ω - μ 0 * jetTerm (e 0) (2 * β) ω =
      (f ω - μ 0 * D.b 0 ω) + μ 0 * (D.b 0 ω - jetTerm (e 0) (2 * β) ω) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hμ]
  nlinarith [mul_le_mul_of_nonneg_left hj hμ.le]

/-- **Slow variation of `f` at infinity** (`J = 0`): `|f(ω+ζ) - f(ω)| ≤ εf(ω)` for `|ζ| ≤ R`, `|ω| ≥ ρ`. -/
theorem f_slow : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ ω ζ : Freq d, ρ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
    |f (ω + ζ) - f ω| ≤ ε * f ω := by
  intro R hR ε hε
  obtain ⟨c, hc, hlow⟩ := M.f_lower
  obtain ⟨K, hK, hjet⟩ := M.f_jet
  have hμ := M.density.mu0_pos
  have hβ := M.beta_nonneg
  have hγR : 0 < γR := by
    have := M.gammaR; have : (0 : ℝ) < d := by exact_mod_cast M.d_pos
    linarith
  obtain ⟨ρ1, hρ1, hJ⟩ := jet_slow (M.basis.e_cont 0) (2 * β) hR (ε := ε * c / (3 * μ 0)) (by positivity)
  set A := K * (2 ^ (2 * β + γR) + 1)
  have hA : 0 ≤ A := by positivity
  set η := ε * c / (3 * (A + 1))
  have hη : 0 < η := by positivity
  obtain ⟨ρ0, hρ0⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop hγR).eventually (gt_mem_nhds hη))
  refine ⟨max (max ρ0 ρ1) (2 * R + 2), fun ω ζ hω hζ => ?_⟩
  have hω0 : ρ0 ≤ ‖ω‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hω
  have hω1 : ρ1 ≤ ‖ω‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hω
  have hω2 : 2 * R + 2 ≤ ‖ω‖ := le_trans (le_max_right _ _) hω
  set n := ‖ω‖ with hn_def
  have hn : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hnn : |‖ω + ζ‖ - n| ≤ ‖ζ‖ := by
    have := abs_norm_sub_norm_le (ω + ζ) ω
    rwa [add_sub_cancel_left] at this
  have hn' : n / 2 ≤ ‖ω + ζ‖ := by have := (abs_le.1 hnn).1; linarith
  have hn'1 : 1 ≤ ‖ω + ζ‖ := by linarith
  set s := 2 * β + γR
  have hs : 0 ≤ s := by positivity
  have hpow' : ‖ω + ζ‖ ^ (-s) ≤ 2 ^ s * n ^ (-s) := by
    calc ‖ω + ζ‖ ^ (-s) ≤ (n / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hn' (by linarith)
      _ = 2 ^ s * n ^ (-s) := by
        rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, inv_inv, mul_comm]
  have hsplit : n ^ (-s) = n ^ (-γR) * n ^ (-(2 * β)) := by
    rw [← Real.rpow_add hn]; congr 1; simp only [s]; ring
  have hsmall : n ^ (-γR) < η := hρ0 n hω0
  have hq := hJ ω ζ hω1 hζ
  have h1 := hjet (ω + ζ) hn'1
  have h2 := hjet ω hn1
  have hP : 0 ≤ n ^ (-(2 * β)) := Real.rpow_nonneg hn.le _
  have hγ0 : 0 ≤ n ^ (-γR) := Real.rpow_nonneg hn.le _
  have hfl := hlow ω hn1
  -- assemble
  have e : f (ω + ζ) - f ω = (f (ω + ζ) - μ 0 * jetTerm (e 0) (2 * β) (ω + ζ)) +
      μ 0 * (jetTerm (e 0) (2 * β) (ω + ζ) - jetTerm (e 0) (2 * β) ω) -
      (f ω - μ 0 * jetTerm (e 0) (2 * β) ω) := by ring
  have hmain : |f (ω + ζ) - f ω| ≤ A * n ^ (-s) + μ 0 * (ε * c / (3 * μ 0) * n ^ (-(2 * β))) := by
    rw [e]
    have htri : ∀ X Y Z : ℝ, |X + μ 0 * Y - Z| ≤ |X| + μ 0 * |Y| + |Z| := by
      intro X Y Z
      calc |X + μ 0 * Y - Z| ≤ |X + μ 0 * Y| + |Z| := abs_sub _ _
        _ ≤ |X| + |μ 0 * Y| + |Z| := by gcongr; exact abs_add_le _ _
        _ = |X| + μ 0 * |Y| + |Z| := by rw [abs_mul, abs_of_pos hμ]
    refine (htri _ _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hq hμ.le
    have hK1 : K * ‖ω + ζ‖ ^ (-s) ≤ K * (2 ^ s * n ^ (-s)) := mul_le_mul_of_nonneg_left hpow' hK
    have : A * n ^ (-s) = K * (2 ^ s * n ^ (-s)) + K * n ^ (-s) := by simp only [A, s]; ring
    linarith
  have hA' : A * n ^ (-s) ≤ ε * c / 3 * n ^ (-(2 * β)) := by
    rw [hsplit]
    have : A * n ^ (-γR) ≤ ε * c / 3 := by
      calc A * n ^ (-γR) ≤ (A + 1) * η := by nlinarith
        _ = ε * c / 3 := by simp only [η]; field_simp
    calc A * (n ^ (-γR) * n ^ (-(2 * β))) = (A * n ^ (-γR)) * n ^ (-(2 * β)) := by ring
      _ ≤ ε * c / 3 * n ^ (-(2 * β)) := mul_le_mul_of_nonneg_right this hP
  have hμc : μ 0 * (ε * c / (3 * μ 0) * n ^ (-(2 * β))) = ε * c / 3 * n ^ (-(2 * β)) := by
    field_simp
  calc |f (ω + ζ) - f ω| ≤ ε * c / 3 * n ^ (-(2 * β)) + ε * c / 3 * n ^ (-(2 * β)) := by linarith
    _ ≤ ε * (c * n ^ (-(2 * β))) := by nlinarith [mul_nonneg (mul_nonneg hε.le hc.le) hP]
    _ ≤ ε * f ω := mul_le_mul_of_nonneg_left hfl hε.le

/-- Slow variation of the even part `gE f`, in the coordinates of the folding. -/
theorem gE_slow : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ ρ : ℝ, ∀ y : Fin d → ℝ,
    ρ ≤ ‖(WithLp.toLp 2 y : Freq d)‖ → ∀ ζ : Freq d, ‖ζ‖ ≤ R →
      |gE f (y + WithLp.ofLp ζ) - gE f y| ≤ ε * gE f y := by
  intro R hR ε hε
  obtain ⟨ρ, hρ⟩ := M.f_slow R hR ε hε
  refine ⟨ρ, fun y hy ζ hζ => ?_⟩
  set ω : Freq d := WithLp.toLp 2 y
  have e1 : (WithLp.toLp 2 (y + WithLp.ofLp ζ) : Freq d) = ω + ζ := by
    rw [WithLp.toLp_add, WithLp.toLp_ofLp]
  have a1 := hρ ω ζ hy hζ
  have a2 := hρ (-ω) (-ζ) (by rwa [norm_neg]) (by rwa [norm_neg])
  simp only [gE, fsym, e1]
  rw [neg_add]
  have : (f (ω + ζ) + f (-ω + -ζ)) / 2 - (f ω + f (-ω)) / 2 =
      ((f (ω + ζ) - f ω) + (f (-ω + -ζ) - f (-ω))) / 2 := by ring
  rw [this, abs_div, abs_two]
  have := abs_add_le (f (ω + ζ) - f ω) (f (-ω + -ζ) - f (-ω))
  linarith

/-- **(H1)**: the local slow variation of the folded companion density on `C_h^{1-c}`. -/
theorem locSlow_gE : LocSlow (fun h => foldE h (gE f)) (1 - D.c) :=
  locSlow_foldE_of_slow (fun h hh hh1 y => (M.foldDens_gE hh hh1).summable y) M.gE_slow
    (by linarith [M.design.c_lt_one])

end Microergodic.GridModelPaper

namespace Microergodic

/-- **Theorem `thm:grid`(a) for `J = 0`** (companion paper, Theorem 5(a), one basis function): under the paper's
model, `√D_N (μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ)`. No analytic input is assumed. -/
theorem thm_grid_a_J0_model (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, ProbabilityTheory.HasLaw (ξ N) (ProbabilityTheory.multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    MeasureTheory.TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_J0_L D f μ e β γ γR M M.locSlow_gE M.hasSum_rhoT ξ hξ hY

/-- **The pilot for `J = 0`** (companion paper): `h^{-d/2}(log μ̂^h_{N,0} - log μ_0) = O_P(1)` under the paper's
model, with no analytic input assumed. -/
theorem grid_pilot_J0_model (D : GridDesign d 0) (f : Freq d → ℝ) (μ : Fin 1 → ℝ) (e : Fin 1 → Freq d → ℝ) (β : ℝ)
    (γ : Fin 1 → ℝ) (γR : ℝ) (M : GridModelPaper D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, ProbabilityTheory.HasLaw (ξ N) (ProbabilityTheory.multivariateGaussian 0 (D.S f N)) (P N)) :
    AsymptoticStats.IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  grid_pilot_J0_L D f μ e β γ γR M M.locSlow_gE M.hasSum_rhoT ξ hξ

end Microergodic
