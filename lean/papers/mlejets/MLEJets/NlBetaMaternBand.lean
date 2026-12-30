import MLEJets.NlBetaInfo

/-!
# `ass:nlbeta`(iii) for Matérn, every dimension

Paper: `supp/part2.tex`, after `ass:nlbeta`:

> "Parts (ii)–(iv) hold for Matérn in every dimension […]: `log(f_ϑ/f_{ϑ₀}) = (τ−τ₀) − 2(β−β₀)log|ω| + O(|ω|^{-2})`
> varies on the band by `2|β−β₀|log 2` along each ray, giving (iii)."

The Matérn log-density is `log f_{τ,β,a}(ω) = τ − β log(a + |ω|²)` (`a = α²` the squared inverse range, `β = ν + d/2`).
We prove `AssNlBetaBand` for it with the range in a compact `[m, M] ⊂ (0,∞)` (the range a jet coordinate, `d ≥ 4`, or
held anywhere in `[m,M]`), all `τ`, `β` and every `d ≥ 1`.

The route is the paper's, made quantitative on two sub-bands `S₁ = {K/2 ≤ |ω| ≤ 3K/5}`, `S₂ = {9K/10 ≤ |ω| ≤ K}`:
writing `ℓ − ℓ₀ − c = c' − h(|ω|)`, `h = (β−β₀)log(a+|ω|²) + β₀{log(a+|ω|²) − log(a₀+|ω|²)}`,
* `log(a+ρ₂) − log(a+ρ₁) ≥ log(3/2)` for `ρ₁ ∈ S₁`, `ρ₂ ∈ S₂` (`K² ≥ 2M`);
* `|log(a+ρ) − log(a₀+ρ)| ≤ |a−a₀|/ρ` (`abs_log_sub_log_le`), the `O(|ω|^{-2})` term;
* hence `|h(r₂) − h(r₁)| ≥ |β−β₀|log(3/2)/2` once `|β−β₀| ≥ 1/log K` and `K` is large, so `|c' − h| ≥ δ/2` on all
  of `S₁` or on all of `S₂` (`band_split_lower`), each of volume `≍ K^d` (`vol_annulus`).

* **`matern_assNlBetaBand`**: `AssNlBetaBand maternLog (β-coordinate) ϑ₀ () Θ univ` for every `Θ` whose range
  coordinate lies in `[m, M]`, `0 < m`, with `a₀ ∈ [m,M]`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Module

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Matérn log-density `log f_{τ,β,a}(ω) = τ − β log(a + |ω|²)`, parameter `(τ, β, a)`. -/
def maternLog (p : ℝ × ℝ × ℝ) (_ : Unit) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.1 - p.2.1 * Real.log (p.2.2 + ‖ω‖ ^ 2)

/-- `|log x − log y| ≤ |x − y|/ρ` for `x, y ≥ ρ > 0`. -/
lemma abs_log_sub_log_le {x y ρ : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ x) (hy : ρ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / ρ := by
  have hx0 : 0 < x := hρ.trans_le hx
  have hy0 : 0 < y := hρ.trans_le hy
  have h1 : Real.log x - Real.log y ≤ (x - y) / y := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [sub_div, div_self hy0.ne'] at *; linarith
  have h2 : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [sub_div, div_self hx0.ne'] at *; linarith
  have e1 : (x - y) / y ≤ |x - y| / ρ :=
    (div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hρ hy)
  have e2 : (y - x) / x ≤ |x - y| / ρ := by
    rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hρ hx)
  rw [abs_le]; constructor <;> linarith

/-- **The volume of an annulus**: `|{αK ≤ |ω| ≤ α'K}| = (α'^d − α^d)K^d|B₁|`. -/
lemma vol_annulus (hd : 1 ≤ d) {α α' K : ℝ} (hα : 0 ≤ α) (hαα : α ≤ α') (hK : 0 < K) :
    volume.real {ω : E | α * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ α' * K} =
      (α' ^ d - α ^ d) * K ^ d * volume.real (ball (0 : E) 1) := by
  have hset : {ω : E | α * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ α' * K} = closedBall (0 : E) (α' * K) \ ball (0 : E) (α * K) := by
    ext ω; simp [mem_closedBall_zero_iff, mem_ball_zero_iff, and_comm]
  have hsub : ball (0 : E) (α * K) ⊆ closedBall (0 : E) (α' * K) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hαα hK.le))
  rw [hset, measureReal_sdiff hsub measurableSet_ball (measure_closedBall_lt_top).ne,
    Measure.addHaar_real_closedBall _ _ (mul_nonneg (hα.trans hαα) hK.le)]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hb : volume.real (ball (0 : E) (α * K)) = (α * K) ^ finrank ℝ E * volume.real (ball (0 : E) 1) := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, Measure.addHaar_real_closedBall _ _ (by positivity)]
  rw [hb, finrank_euclideanSpace_fin, mul_pow, mul_pow]
  ring

/-- `c_vol = min{(3/5)^d − (1/2)^d, 1 − (9/10)^d}·|B₁|`, the volume of the smaller sub-band over `K^d`. -/
def cvol (d : ℕ) : ℝ := min ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) (1 - (9 / 10) ^ d) * volume.real (ball (0 : E) 1)

lemma cvol_pos (hd : 1 ≤ d) : 0 < cvol (d := d) d := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hV : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h1 : (1 / 2 : ℝ) ^ d < (3 / 5) ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h2 : (9 / 10 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact mul_pos (lt_min (by linarith) (by linarith)) hV

/-- **Lower bound from one good sub-band**: if `c ≤ F` on all of `S₁ = {K/2 ≤ |ω| ≤ 3K/5}` or on all of
`S₂ = {9K/10 ≤ |ω| ≤ K}` (`0 ≤ F ≤ 1` measurable, `c ≥ 0`), then `c·c_vol·K^d ≤ ∫_{K/2≤|ω|≤K} F`. -/
lemma band_split_lower (hd : 1 ≤ d) {F : E → ℝ} (hFm : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1)
    {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c)
    (h : (∀ ω : E, K / 2 ≤ ‖ω‖ → ‖ω‖ ≤ 3 / 5 * K → c ≤ F ω) ∨
      (∀ ω : E, 9 / 10 * K ≤ ‖ω‖ → ‖ω‖ ≤ K → c ≤ F ω)) :
    c * (cvol (d := d) d * K ^ d) ≤ ∫ ω in {ω : E | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K}, F ω := by
  set band := {ω : E | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K}
  have hbm : MeasurableSet band :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hbsub : band ⊆ closedBall (0 : E) K := fun ω hω => by
    rw [mem_closedBall_zero_iff]; exact hω.2
  have hbfin : volume band ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hbsub)
  have hint : IntegrableOn F band := by
    refine Measure.integrableOn_of_bounded (M := 1) hbfin hFm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]; exact hF1 ω
  have hV := (cvol_pos (d := d) hd).le
  have key : ∀ α α' : ℝ, 1 / 2 ≤ α → α ≤ α' → α' ≤ 1 →
      min ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) (1 - (9 / 10) ^ d) ≤ α' ^ d - α ^ d →
      (∀ ω : E, α * K ≤ ‖ω‖ → ‖ω‖ ≤ α' * K → c ≤ F ω) →
      c * (cvol (d := d) d * K ^ d) ≤ ∫ ω in band, F ω := by
    intro α α' h1 h2 h3 hmin hS
    set S := {ω : E | α * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ α' * K}
    have hSm : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
    have hSsub : S ⊆ band := fun ω hω => ⟨by nlinarith [hω.1], by nlinarith [hω.2]⟩
    have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hbfin (measure_mono hSsub)
    have hge := setIntegral_ge_of_const_le_real hSm hSfin (fun ω hω => hS ω hω.1 hω.2) (hint.mono_set hSsub)
    have hmono : ∫ ω in S, F ω ≤ ∫ ω in band, F ω :=
      setIntegral_mono_set hint (ae_of_all _ fun ω => hF0 ω) (Eventually.of_forall hSsub)
    rw [vol_annulus hd (by linarith) h2 hK] at hge
    have hV1 : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
    have hKd : 0 ≤ K ^ d := by positivity
    calc c * (cvol (d := d) d * K ^ d)
        = c * (min ((3 / 5 : ℝ) ^ d - (1 / 2) ^ d) (1 - (9 / 10) ^ d) * K ^ d *
            volume.real (ball (0 : E) 1)) := by rw [cvol]; ring
      _ ≤ c * ((α' ^ d - α ^ d) * K ^ d * volume.real (ball (0 : E) 1)) := by gcongr
      _ ≤ _ := hge.trans hmono
  rcases h with h | h
  · exact key (1 / 2) (3 / 5) le_rfl (by norm_num) (by norm_num) (min_le_left _ _)
      (fun ω h1 h2 => h ω (by linarith) h2)
  · exact key (9 / 10) 1 (by norm_num) (by norm_num) le_rfl (by rw [one_pow]; exact min_le_right _ _)
      (fun ω h1 h2 => h ω h1 (by linarith))

/-- The radial part `h(ω) = (β−β₀)log(a+|ω|²) + β₀{log(a+|ω|²) − log(a₀+|ω|²)}` of `ℓ − ℓ₀`. -/
lemma maternLog_sub (p p0 : ℝ × ℝ × ℝ) (c : ℝ) (ω : E) :
    maternLog p () ω - maternLog p0 () ω - c = (p.1 - p0.1 - c) -
      ((p.2.1 - p0.2.1) * Real.log (p.2.2 + ‖ω‖ ^ 2) +
        p0.2.1 * (Real.log (p.2.2 + ‖ω‖ ^ 2) - Real.log (p0.2.2 + ‖ω‖ ^ 2))) := by
  simp only [maternLog]; ring

/-- **The radial variation across the band**: for `|ω₁| ∈ [K/2, 3K/5]`, `|ω₂| ∈ [9K/10, K]`, `a, a₀ ∈ [m, M]`,
`K ≥ max(2, 2M, 16|β₀|M/log(3/2))` and `|β−β₀| ≥ 1/log K`: `|h(ω₂) − h(ω₁)| ≥ |β−β₀|log(3/2)/2`. -/
lemma matern_radial_gap {m M a a0 b β0 K : ℝ} (hm : 0 < m) (ha : a ∈ Icc m M) (ha0 : a0 ∈ Icc m M)
    (hK2 : 2 ≤ K) (hKM : 2 * M ≤ K) (hKβ : 16 * |β0| * M / Real.log (3 / 2) ≤ K)
    (hb : 1 / Real.log K ≤ |b|) {r1 r2 : ℝ} (h11 : K / 2 ≤ r1) (h12 : r1 ≤ 3 / 5 * K) (h21 : 9 / 10 * K ≤ r2)
    (h22 : r2 ≤ K) :
    |b| * Real.log (3 / 2) / 2 ≤
      |(b * Real.log (a + r2 ^ 2) + β0 * (Real.log (a + r2 ^ 2) - Real.log (a0 + r2 ^ 2))) -
        (b * Real.log (a + r1 ^ 2) + β0 * (Real.log (a + r1 ^ 2) - Real.log (a0 + r1 ^ 2)))| := by
  obtain ⟨ham, haM⟩ := ha
  obtain ⟨ha0m, ha0M⟩ := ha0
  have hK0 : 0 < K := by linarith
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  have hlKK : Real.log K ≤ K := (Real.log_le_sub_one_of_pos hK0).trans (by linarith)
  have hr1 : 0 < r1 := by linarith
  have hr2 : 0 < r2 := by linarith
  have hρ1 : K ^ 2 / 4 ≤ r1 ^ 2 := by nlinarith
  have hρ2 : K ^ 2 / 4 ≤ r2 ^ 2 := by nlinarith
  have hKsq : 2 * M ≤ K ^ 2 := by nlinarith
  -- (i) the log gap
  have hgap : Real.log (3 / 2) ≤ Real.log (a + r2 ^ 2) - Real.log (a + r1 ^ 2) := by
    have h1 : 3 / 2 * (a + r1 ^ 2) ≤ a + r2 ^ 2 := by nlinarith
    have hpos : 0 < a + r1 ^ 2 := by have := hm.trans_le ham; positivity
    have := Real.log_le_log (by nlinarith) h1
    rw [Real.log_mul (by norm_num) hpos.ne'] at this
    linarith
  -- (ii) the range correction
  have hD : ∀ r : ℝ, K ^ 2 / 4 ≤ r ^ 2 →
      |Real.log (a + r ^ 2) - Real.log (a0 + r ^ 2)| ≤ 4 * M / K ^ 2 := fun r hr => by
    have hK2' : 0 < K ^ 2 / 4 := by positivity
    refine (abs_log_sub_log_le hK2' (by linarith) (by linarith)).trans ?_
    rw [show a + r ^ 2 - (a0 + r ^ 2) = a - a0 by ring, div_le_div_iff₀ hK2' (by positivity)]
    have : |a - a0| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hD1 := hD r1 hρ1
  have hD2 := hD r2 hρ2
  -- (iii) the smallness of the correction
  have hsmall : |β0| * (8 * M / K ^ 2) ≤ |b| * Real.log (3 / 2) / 2 := by
    have hb' : Real.log (3 / 2) / (2 * K) ≤ |b| * Real.log (3 / 2) / 2 := by
      have : 1 / K ≤ |b| := (one_div_le_one_div_of_le hlK hlKK).trans hb
      calc Real.log (3 / 2) / (2 * K) = (1 / K) * Real.log (3 / 2) / 2 := by field_simp
        _ ≤ |b| * Real.log (3 / 2) / 2 := by gcongr
    refine le_trans ?_ hb'
    have hKβ' : 16 * |β0| * M ≤ K * Real.log (3 / 2) := by rwa [div_le_iff₀ hl32] at hKβ
    rw [show |β0| * (8 * M / K ^ 2) = (16 * |β0| * M) / (2 * K ^ 2) by ring, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hM0 : 0 ≤ M := by linarith
    nlinarith [abs_nonneg β0]
  -- combine
  set X := Real.log (a + r2 ^ 2) - Real.log (a + r1 ^ 2)
  set D1 := Real.log (a + r1 ^ 2) - Real.log (a0 + r1 ^ 2)
  set D2 := Real.log (a + r2 ^ 2) - Real.log (a0 + r2 ^ 2)
  have e : (b * Real.log (a + r2 ^ 2) + β0 * D2) - (b * Real.log (a + r1 ^ 2) + β0 * D1) =
      b * X + β0 * (D2 - D1) := by simp only [X]; ring
  rw [e]
  have hbX : |b| * Real.log (3 / 2) ≤ |b * X| := by
    rw [abs_mul, abs_of_pos (hl32.trans_le hgap)]; exact mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
  have hβD : |β0 * (D2 - D1)| ≤ |β0| * (8 * M / K ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |D2 - D1| ≤ |D2| + |D1| := abs_sub _ _
      _ ≤ 4 * M / K ^ 2 + 4 * M / K ^ 2 := add_le_add hD2 hD1
      _ = 8 * M / K ^ 2 := by ring
  have htri : |b * X| - |β0 * (D2 - D1)| ≤ |b * X + β0 * (D2 - D1)| := by
    have := abs_sub_abs_le_abs_sub (b * X) (-(β0 * (D2 - D1)))
    rwa [sub_neg_eq_add, abs_neg] at this
  linarith

lemma measurable_maternLog (p : ℝ × ℝ × ℝ) (η : Unit) : Measurable (maternLog (d := d) p η) :=
  measurable_const.sub (measurable_const.mul
    (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2))))

/-- **`ass:nlbeta`(iii) for Matérn, every `d ≥ 1`**: for `log f_{τ,β,a} = τ − β log(a+|ω|²)` with the range
`a` in `[m, M]`, `m > 0` (on `Θ` and at the truth), there are `c, K₀ > 0` such that for `K ≥ K₀`, `ϑ ∈ Θ`,
`|β − β₀| ≥ 1/log K` and every `c' ∈ ℝ`, `K^{-d}∫_{K/2≤|ω|≤K}min{(ℓ_ϑ − ℓ_{ϑ₀} − c')², 1} ≥ c min{(β−β₀)², 1}`. -/
theorem matern_assNlBetaBand (hd : 1 ≤ d) {m M : ℝ} (hm : 0 < m) (Θ : Set (ℝ × ℝ × ℝ))
    (hΘ : ∀ p ∈ Θ, p.2.2 ∈ Icc m M) (p0 : ℝ × ℝ × ℝ) (hp0 : p0.2.2 ∈ Icc m M) :
    AssNlBetaBand (d := d) maternLog (fun p => p.2.1) p0 () Θ univ := by
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hl32' : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  set κ : ℝ := (Real.log (3 / 2) / 4) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ]; have : Real.log (3 / 2) / 4 ≤ 1 := by linarith
    nlinarith
  refine ⟨κ * cvol (d := d) d, max (max 2 (2 * M)) (16 * |p0.2.1| * M / Real.log (3 / 2)),
    mul_pos hκ0 (cvol_pos hd), fun K hK p hp η _ hb a' => ?_⟩
  have hK2 : 2 ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hKM : 2 * M ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hKβ : 16 * |p0.2.1| * M / Real.log (3 / 2) ≤ K := (le_max_right _ _).trans hK
  have hK0 : 0 < K := by linarith
  set b := p.2.1 - p0.2.1
  set δ := |b| * Real.log (3 / 2) / 2
  have hδ0 : 0 ≤ δ := by positivity
  set c' := p.1 - p0.1 - a'
  set h : E → ℝ := fun ω => b * Real.log (p.2.2 + ‖ω‖ ^ 2) +
    p0.2.1 * (Real.log (p.2.2 + ‖ω‖ ^ 2) - Real.log (p0.2.2 + ‖ω‖ ^ 2))
  set F : E → ℝ := fun ω => min ((maternLog p η ω - maternLog p0 () ω - a') ^ 2) 1
  have hFeq : ∀ ω, F ω = min ((c' - h ω) ^ 2) 1 := fun ω => by
    simp only [F]; rw [show maternLog p η ω = maternLog p () ω from rfl, maternLog_sub]
  set c0 := min (δ ^ 2 / 4) 1
  have hF : ∀ ω, δ / 2 ≤ |c' - h ω| → c0 ≤ F ω := fun ω hω => by
    rw [hFeq]
    refine min_le_min_right _ ?_
    have := pow_le_pow_left₀ (by positivity) hω 2
    rw [sq_abs] at this; nlinarith
  have hsplit : (∀ ω : E, K / 2 ≤ ‖ω‖ → ‖ω‖ ≤ 3 / 5 * K → c0 ≤ F ω) ∨
      (∀ ω : E, 9 / 10 * K ≤ ‖ω‖ → ‖ω‖ ≤ K → c0 ≤ F ω) := by
    by_cases H : ∃ ω1 : E, K / 2 ≤ ‖ω1‖ ∧ ‖ω1‖ ≤ 3 / 5 * K ∧ |c' - h ω1| < δ / 2
    · right
      obtain ⟨ω1, h11, h12, h13⟩ := H
      intro ω2 h21 h22
      refine hF ω2 ?_
      have hgap : δ ≤ |h ω2 - h ω1| := matern_radial_gap hm (hΘ p hp) hp0 hK2 hKM hKβ hb h11 h12 h21 h22
      have e : h ω2 - h ω1 = (c' - h ω1) - (c' - h ω2) := by ring
      have := abs_sub (c' - h ω1) (c' - h ω2)
      rw [← e] at this
      linarith
    · left
      push Not at H
      exact fun ω h1 h2 => hF ω (H ω h1 h2)
  have hFm : Measurable F :=
    ((((measurable_maternLog p η).sub (measurable_maternLog p0 ())).sub measurable_const).pow_const 2).min
      measurable_const
  have hlow := band_split_lower hd hFm (fun ω => le_min (sq_nonneg _) zero_le_one) (fun ω => min_le_right _ _)
    hK0 (le_min (by positivity) zero_le_one) hsplit
  have hc0 : κ * min (b ^ 2) 1 ≤ c0 := by
    have e : δ ^ 2 / 4 = κ * b ^ 2 := by
      simp only [δ, κ]
      rw [show (|b| * Real.log (3 / 2) / 2) ^ 2 = |b| ^ 2 * Real.log (3 / 2) ^ 2 / 4 by ring, sq_abs]; ring
    show κ * min (b ^ 2) 1 ≤ min (δ ^ 2 / 4) 1
    rw [e]
    rcases le_total (b ^ 2) 1 with hb1 | hb1
    · rw [min_eq_left hb1]; exact le_min le_rfl (by nlinarith)
    · rw [min_eq_right hb1, mul_one]; exact le_min (by nlinarith) hκ1
  have hKd : K⁻¹ ^ d * K ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hK0.ne', one_pow]
  have hcv := (cvol_pos (d := d) hd).le
  calc κ * cvol (d := d) d * min ((p.2.1 - p0.2.1) ^ 2) 1 = (κ * min (b ^ 2) 1) * cvol (d := d) d := by ring
    _ ≤ c0 * cvol (d := d) d := by gcongr
    _ = K⁻¹ ^ d * (c0 * (cvol (d := d) d * K ^ d)) := by
        rw [show K⁻¹ ^ d * (c0 * (cvol (d := d) d * K ^ d)) = (K⁻¹ ^ d * K ^ d) * (c0 * cvol (d := d) d) by ring,
          hKd, one_mul]
    _ ≤ K⁻¹ ^ d * ∫ ω in {ω : E | K / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ K}, F ω := by gcongr

end MLEJets.NlBeta
